import RPH.LogFactors
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

/-- Factoriality for each regular local domain in the logarithmic charts. -/
theorem RPH.LogForm.regularFactorial : RPH.LogForm.RegularFactorial :=
  fun R _ _ _ => IsRegularLocalRing.uniqueFactorizationMonoid R
