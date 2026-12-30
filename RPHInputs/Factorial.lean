module

public import RPH.LogFactors
public import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

@[expose] public section


/-- Factoriality for each regular local domain in the logarithmic charts. -/
theorem RPH.LogForm.regularFactorial : RPH.LogForm.RegularFactorial :=
  fun R _ _ _ => IsRegularLocalRing.uniqueFactorizationMonoid R
