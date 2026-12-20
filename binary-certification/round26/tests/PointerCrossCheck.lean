import Round26Fixtures

open SmallDiameterColoring.SIM26.Fixtures

#eval (fixtures.take 6).map (fun f =>
  (f.id, (fixtureRow f).map (·.splitOn "\t" |>.drop 3)))
