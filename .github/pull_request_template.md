## Change and source

Link the issue or discussion comment, the affected passage, and its manuscript revision.

Use `Closes #number` for a fully resolved infrastructure issue and `Refs #number`
for a partial change. Include a review record for textbook corrections. Use
`Refs #number` in human-authored textbook PRs.

For automated textbook PRs, the follow-up job adds a closing block from the
review records. Linked issues close at merge, and Pages publication follows.
For a partial correction, remove the entire closing block and keep the separate
`<!-- reader-closes:managed -->` marker. If publication fails and the correction
is still unavailable, reopen the source issue. Use the `close after publication`
label when an open issue should close only after a successful Pages deployment.

## Verification

Describe the change readers will see and the checks you ran. For a tracked correction,
include the review record from the [maintainer guide](https://github.com/Maokami/programming-languages/blob/curriculum-v1.2/docs/feedback-maintenance.ko.md).

## License

By opening this PR you license your contribution under the repository's terms: CC BY 4.0 for textbook content and Apache-2.0 for code (see README, “라이선스”).
