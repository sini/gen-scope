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
  css =
    let
      inherit (nest.css) parseCompound parseCssSel;
    in
    {
      test-star = {
        expr = parseCssSel "*";
        expected = {
          selTag = "star";
        };
      };
      test-id = {
        expr = parseCssSel "#web-1";
        expected = {
          selTag = "id";
          name = "web-1";
        };
      };
      test-class = {
        expr = parseCssSel ".nixos";
        expected = {
          selTag = "class";
          name = "nixos";
        };
      };
      test-attr-eq = {
        expr = parseCssSel "[env=prod]";
        expected = {
          selTag = "attr";
          key = "env";
          val = "prod";
        };
      };
      test-attr-exists = {
        expr = parseCssSel "[system]";
        expected = {
          selTag = "attrExists";
          key = "system";
        };
      };
      test-name = {
        expr = parseCssSel "server";
        expected = {
          selTag = "name";
          name = "server";
        };
      };
      test-compound-and = {
        expr = parseCssSel "#web-1[env=prod]";
        expected = [
          {
            selTag = "id";
            name = "web-1";
          }
          {
            selTag = "attr";
            key = "env";
            val = "prod";
          }
        ];
      };
      test-or = {
        expr = parseCssSel "server,web";
        expected = {
          selTag = "or";
          selectors = [
            {
              selTag = "name";
              name = "server";
            }
            {
              selTag = "name";
              name = "web";
            }
          ];
        };
      };
      test-child-combinator = {
        expr = parseCssSel "prod > web";
        expected = {
          selTag = "child";
          parentSel = {
            selTag = "name";
            name = "prod";
          };
          childSel = {
            selTag = "name";
            name = "web";
          };
        };
      };
      test-descendant-combinator = {
        expr = parseCssSel "prod + web";
        expected = {
          selTag = "descendant";
          ancestorSel = {
            selTag = "name";
            name = "prod";
          };
          descendantSel = {
            selTag = "name";
            name = "web";
          };
        };
      };
      test-pseudo-not = {
        expr = parseCssSel ":not(server)";
        expected = {
          selTag = "not";
          selector = {
            selTag = "name";
            name = "server";
          };
        };
      };
      test-pseudo-has = {
        expr = parseCssSel ":has(admin)";
        expected = {
          selTag = "has";
          selector = {
            selTag = "name";
            name = "admin";
          };
        };
      };
    };
}
