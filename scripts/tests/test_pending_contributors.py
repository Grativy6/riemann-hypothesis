import io
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import contributors


def pull(number, state="OPEN", login="alice", kind="User"):
    author = {"__typename": kind, "login": login} if login else None
    return {"number": number, "title": "A contribution", "state": state, "author": author}


class PendingContributorsTest(unittest.TestCase):
    def test_pending_batch_counts_each_eligible_pr_once(self):
        prs = {n: pull(n) for n in range(1, 53)}
        prs.update({2: pull(2, "CLOSED"), 3: pull(3, login="s-celles-bot"),
                    4: pull(4, kind="Bot"), 5: pull(5, login=None), 6: pull(6, "MERGED")})
        prs[7]["title"] = "chore: batch m123"
        batches = []

        def lookup(variables, query):
            fields = re.findall(r"(pr\d+): pullRequest\(number: (\d+)\)", query)
            batches.append([int(n) for _, n in fields])
            return {"data": {"repository": {alias: prs[int(n)] for alias, n in fields}}}

        args = ["contributors.py", "--pending", *map(str, prs), "3", "52"]
        with patch.object(sys, "argv", args), patch.object(sys, "stdout", new_callable=io.StringIO) as out, \
             patch.object(contributors, "merged", side_effect=[[prs[1]], []]), \
             patch.object(contributors, "gh_graphql", side_effect=lookup):
            contributors.main()
        self.assertEqual(batches, [list(range(2, 52)), [52]])
        rows = re.findall(r"^- \[([^\]]+)\].*?: \[(\d+) merged\]", out.getvalue(), re.MULTILINE)
        self.assertEqual(rows, [("alice", "47"), ("s-celles", "1")])

    def test_empty_and_missing(self):
        reply = {"data": {"repository": {"pr0": None}}}
        with patch.object(contributors, "gh_graphql", return_value=reply) as lookup:
            self.assertEqual(list(contributors.pending([])), [])
            lookup.assert_not_called()
            with self.assertRaisesRegex(SystemExit, "#17"):
                list(contributors.pending([17]))
