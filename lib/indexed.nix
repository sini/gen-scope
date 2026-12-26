let
  b = builtins;
  tag = "indexed-groups/1";
  is = v: b.isList v && b.length v == 3 && b.elemAt v 0 == tag;
  build = decode: tree: [
    tag
    decode
    tree
  ];
  data = v: b.elemAt v 2;
  refuse = detail: throw ("gen-scope.nta: indexed family: " + detail);
  route =
    fam: name:
    let
      decode = b.elemAt fam 1;
      steps = if decode == "json-path" then (import ./safe-route.nix) name else decode name;
    in
    if decode != "json-path" && !b.isFunction decode then
      refuse "expected a route function"
    else if steps == null || (b.isList steps && b.all b.isString steps) then
      steps
    else
      refuse ("invalid route for " + b.toJSON name);
  node = n: if b.isAttrs n && n ? g && n ? u then n else refuse "expected a node with g and u";
  edges =
    n:
    if !(n ? g && n ? u) then
      refuse "expected a node with g and u"
    else if b.isAttrs n.u then
      n.u
    else
      refuse "expected a child map";
  terminal =
    n:
    let
      t = (node n).g;
    in
    if t == null || (b.isAttrs t && b.isString (t.name or null) && t ? positions) then
      t
    else
      refuse "expected a named terminal";
  step = n: k: if n == null then null else (edges n).${k} or null;
  project =
    f: n:
    let
      t = terminal n;
    in
    {
      g =
        if t == null then
          null
        else
          {
            inherit (t) name;
            positions = f t.name t.positions;
          };
      u = b.mapAttrs (_: project f) (edges n);
    };
  flat =
    fam: parent: n:
    let
      t = terminal n;
      steps = route fam t.name;
      matches =
        p: i:
        if p == null then i == 0 else i > 0 && b.elemAt steps (i - 1) == p.k && matches p.parent (i - 1);
      own =
        if t == null then
          [ ]
        else if steps != null && matches parent (b.length steps) then
          [
            {
              inherit (t) name;
              value = t.positions;
            }
          ]
        else
          refuse ("noncanonical terminal " + b.toJSON t.name);
    in
    own ++ b.concatMap (k: flat fam { inherit k parent; } n.u.${k}) (b.attrNames (edges n));
in
rec {
  inherit build is;
  byName = read: cursor read null;
  # A fast hit must agree with the canonical name. Misses use the ordinary refusal path.
  cursor =
    read: fam:
    let
      # Siblings share a materialized parent prefix. Ancestors keep only reverse links.
      go =
        link: p: n:
        let
          prefix =
            let
              rev = b.genericClosure {
                startSet = link;
                operator = x: x.up;
              };
              len = b.length rev;
            in
            b.genList (i: (b.elemAt rev (len - 1 - i)).step) len;
        in
        k:
        if k == null then
          # The root belongs to freeform. An empty path must use the named lookup.
          if link != [ ] && n ? g.select && n.g.name == b.toJSON p then n.g.select else read (b.toJSON p)
        else if b.isString k then
          go [
            {
              key = if link == [ ] then 0 else (b.head link).key + 1;
              up = link;
              step = k;
            }
          ] (prefix ++ [ k ]) (n.u.${k} or null)
        else
          refuse "expected a string step";
    in
    if is fam && b.elemAt fam 1 == "json-path" && data fam ? cursorRoot then
      go [ ] [ ] (data fam)
    else
      go [ ] [ ] null;
  # The paired form derives both seed addresses and host values from one host attribute.
  prepare =
    attrs: label: f: fam:
    let
      field = b.elemAt fam 1;
      addr = data fam;
      src = attrs.${field}.${label} or null;
    in
    if b.isString field && b.isFunction addr then
      if !is src || b.elemAt src 1 != "json-path" then
        refuse ("expected indexed host field " + field + "." + label)
      else
        let
          base = data src;
          read = f;
        in
        build (b.elemAt src 1) ((project read base) // { inherit base field read; })
    else
      map f fam;
  zip =
    read: make: fam:
    let
      d = data fam;
      f = make;
      go = n: {
        g =
          let
            t = terminal n;
          in
          if t == null then
            null
          else
            (
              { name, positions, ... }:
              let
                members = f t (d.read name positions);
              in
              {
                inherit name;
                positions = members;
                select = read name members;
              }
            )
              t;
        u = b.mapAttrs (_: go) (edges n);
      };
    in
    build (b.elemAt fam 1) ((go d.base) // { cursorRoot = true; });
  presentGroups = f: fam: builtins.mapAttrs f (all fam);
  # the host attribute `a` at a child's coordinates, or `miss`
  hostSel =
    hv: a: name: group: key: miss:
    let
      fam = hv.${a}.${name} or null;
      g = if fam == null || !(builtins.isAttrs fam || is fam) then null else at fam group;
    in
    if g != null && builtins.isAttrs g && g ? ${key} then g.${key} else miss;

  at =
    fam: group:
    if is fam then
      let
        steps = route fam group;
        n = if steps == null then null else b.foldl' step (data fam) steps;
        t = if n == null then null else terminal n;
      in
      if t == null || t.name != group then null else t.positions
    else
      fam.${group} or null;
  map = f: fam: if is fam then build (b.elemAt fam 1) (project f (data fam)) else b.mapAttrs f fam;
  all = fam: if is fam then b.listToAttrs (flat fam null (data fam)) else fam;
}
