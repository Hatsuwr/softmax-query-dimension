# Attention measurements and a second set of windows

26 December 2026. Fixed before computing the new windows.

Recompute the earlier stored block tests at offset floor(N/4) and the separate Gram screen at floor(N/2). Use the paper's three checkpoints, six books in the same order, selections of global (layer,head) pairs, and 1,024 tokens per window. Regenerate the inputs in memory from the original text and frozen model files.

For an additional check use floor(3N/4) as the starting position of a new 1,024-token window in each of the same 18 checkpoint and book combinations. Keep all 18. Retain the same heads, keys and values from rows 0–175, queries at 512 + 73i for i from 0 through 7, and query norm ceilings determined by the model. Use the ceiling as a guard. Apply the two existing storage allocation rules with no tuning. Report every guard failure, the byte totals with metadata, the counts by key depth and the maximum observed relative coordinate differences for admitted original queries. On failed compression fall back to raw storage with the same header and count it. A constant column must remain exact. Evaluate the Gram policy on every global head of the same new windows and retain all reasons for fallback. The Gram test uses a 512-row block. It is a separate experiment.

The new windows use different positions in the same books. They are a paired check on a change of position. They are neither independent books nor new checkpoints. This test measures storage and errors on individual attention outputs. It provides no runtime, full-causal-model or downstream accuracy comparison. The extra random probes of the original test are outside this new protocol.
