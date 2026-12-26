# physlib_Electromagnetism

Lean 4 proofs of classical electromagnetism, building on the
[Physlib fork](https://github.com/TonyXTYan/physlib/tree/9e41c325e7102c87ca15c8f293f622672c34a3e3).
The first task is to map what is already proved and which hypotheses each result needs.

Physlib already derives the [four differential Maxwell equations](https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/ThreeDimension/MaxwellEquations.lean)
from smooth potentials, with a smooth current and extremality for the two sourced laws.
It treats [point charges](https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/Electromagnetism/PointParticle/ThreeDimension.lean)
as tempered distributions. Use those results as starting points.

[EMKit](https://github.com/TonyXTYan/EMKit) is the companion project for teaching and simulation.
See the [contributor notes](AGENTS.md) and [open questions](.ai/memory/project_open-questions.md).

Released under the [Apache 2.0 licence](LICENSE).
