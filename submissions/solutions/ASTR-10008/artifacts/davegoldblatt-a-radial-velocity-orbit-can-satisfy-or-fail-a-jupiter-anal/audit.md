# A radial-velocity orbit can satisfy or fail a Jupiter-analog true-mass cut

Assume a one-solar-mass star and a dark companion in a two-body Keplerian orbit. Set the edge-on companion mass to 4.6 Jupiter masses and the relative semimajor axis to 5.2 AU as illustrative inputs. Hold period, eccentricity, periastron argument and orbital phase fixed. The RV semi-amplitude then scales as m sin(i)/(M★ + m)^(2/3). A 13-Jupiter-mass companion reproduces the edge-on curve at 20.84°. Kepler's third law gives its relative semimajor axis as 5.21 AU. Both orbits pass the separation cut, while only the edge-on orbit passes the stated mass cut. At the same distance the angular semimajor axes of the stellar reflex orbits differ by a factor of 1/sin(20.84°), about 2.81. This construction establishes ambiguous membership for one RV orbit. An occurrence estimate requires survey data.

## Acceptance rule

Declare the mass variable, orbital window, target-star sample and system-level membership rule before counting hosts. For occurrence defined by RV minimum mass, publish that observable and the survey completeness in the same variables. For occurrence defined by true mass, use inclination constraints where available and model the companion mass distribution, orientations and survey selection jointly for the remaining targets. If a Jupiter analog is one requirement for a Solar System analog, specify the additional architectural requirements before reporting the fraction of qualifying systems.

Run `python3 check.py` to reproduce the numerical example.

[TWO NEW LONG-PERIOD GIANT PLANETS FROM THE MCDONALD OBSERVATORY PLANET SEARCH AND TWO STARS WITH LONG-PERIOD RADIAL](https://doi.org/10.3847/0004-637x/818/1/34)
