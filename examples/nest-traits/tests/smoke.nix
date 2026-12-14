{
  lib,
  genScope,
  nest,
  genSchema,
  aspects,
  genAlgebra,
  genGraph,
}:
{
  smoke = {
    test-nest-evaluates = {
      expr = nest ? evalNest;
      expected = true;
    };
    test-selectors-exist = {
      expr = nest ? selectors;
      expected = true;
    };
  };
}
