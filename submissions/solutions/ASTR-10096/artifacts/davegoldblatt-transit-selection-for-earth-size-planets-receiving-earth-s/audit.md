# Transit selection for Earth-size planets receiving Earth’s stellar flux

Take circular orbits, a fixed planet radius small compared with the stellar radius, isotropic orbital orientations for geometric probability, and the same normalized impact parameter for the signal-to-noise comparison. Adopt stellar radius proportional to stellar mass to the 4/5 power and luminosity proportional to stellar mass to the fourth power. At fixed incident flux, the stellar-mass exponents are 2 for orbital distance, −6/5 for geometric transit probability, 5/2 for orbital period, 13/10 for transit duration, and −8/5 for transit depth. With equal per-sample white noise, a common cadence that resolves both transits, and a common continuous observing baseline long compared with both periods, the combined signal-to-noise exponent is −11/5. At 0.5 versus 1 solar mass, the geometric transit probability is 2.297 times as high, the period is 64.6 versus 365.25 days, the mean transit count is 5.657 times as high, and the combined signal-to-noise ratio is 4.595 times as high.

## Acceptance rule

Define a common planet-radius and incident-flux range for a specified transit survey. For each host class, estimate planets per surveyed star by summing the inverse inclusion probabilities of candidates in that range and dividing by the number of surveyed target stars in the class. Calculate inclusion probability as geometric transit probability times the probability of observation, recovery and vetting conditional on a transit. Estimate the conditional probability with survey-specific transit injection and recovery across target stars, orbital periods, transit durations and impact parameters, using the actual observing windows and vetting procedure. Restrict the comparison to a common domain with measurable recovery in both classes and report the occurrence and completeness uncertainties.

Run `python3 check.py` to reproduce the numerical example.

[Analysis of Habitability and Stellar Habitable Zones from Observed Exoplanets](https://doi.org/10.20944/preprints202408.1501.v1)
