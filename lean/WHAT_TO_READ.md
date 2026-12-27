# Reading the continuum proofs

Copyright (C) Dave Goel 2026–now. All rights reserved for the new material.

Start with [the guide](README.md) and [the ten statements](RegistryChallenge.lean). The independent definitions in RegistryChallenge/ import Mathlib and one another. They do not import the library. The following paths are under GranularArching/Theorems.

| Question | Start here |
| --- | --- |
| What does weak boundary traction mean? | PhysicalTrace.lean defines the rowwise normal functional on Euclidean surface measure. It proves uniqueness, the vector formula and agreement with the classical normal for smooth stress. |
| Why does the material bound reach a wall? | TraceTesting.lean uses exponential weights concentrating on a supporting level. ConeTrace.lean tests a countable family of directions. LocalCharts.lean builds a countable cover from local defining functions. ContinuumLaws.lean combines the isotropic shift with these steps for cohesion. |
| Which load is bounded? | SharedFace.lean proves equality on shared faces by testing with a squared smooth cutoff. CapLevel.lean proves the threshold set negligible. LocalPressure.lean handles scalar vertical data on only the needed faces. The result local_floor specifies the physical load and proves strict positivity for every height under its sign and nonemptiness hypotheses. |
| What is assumed on an inner roof? | Roof.lean computes the actual distance gradient, graph normal and area density. RoofTrace.lean takes a one-sided flux limit, and Pieces.lean sums the scalar pairings across a finite partition. PartitionTrace.lean derives interior cancellation. Adjacency.lean counts adjoining pieces. PiecewiseFloor.lean obtains the bound directly from the distributional field and geometric inputs. |
| Which friction coefficients matter? | SiloTrace.lean, SiloBounds.lean and Continuum.lean distinguish the smooth and general wall alternatives. ColumnExample.lean supplies a full weak-balance example under gravity in which the raw corner restriction fails. PhysicalExample.lean connects the example to the scalar weak normal. LateralArea.lean and CircularArea.lean establish the column area formula for specified arcs and for the circle. |
| What changes for a hopper? | HopperFrame.lean, Outlet.lean and SurfaceSplit.lean derive wall projections, outlet friction and the surface split. ThresholdCases.lean handles selection of roots. Screening.lean and Cylinder.lean give the limiting statements. |
| What drives the mound result? | Mound.lean obtains compression before imposing base friction. Footprint.lean handles unused parts of the base. PressureProfiles.lean, ConeMound.lean and Planar.lean give the profile and geometric specializations. |
| How are the models transferred? | YieldField in Continuum.lean admits either bulk law. DPSharp.lean treats optimality. The Variable modules handle local material coefficients. Chimney.lean distinguishes face data from the ambient traction. |

Import GranularArching.Extended to load the complete library. The original root GranularArching is retained for compatibility. The comparison solution imports just the dependency tree of its ten proofs.
