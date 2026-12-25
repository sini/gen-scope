let
  b = builtins;
  hex = i: b.substring i 1 "0123456789abcdef";
  escape = i: "\\u00" + hex (b.div i 16) + hex (i - (b.div i 16) * 16);
  controls = map escape (
    b.filter (
      i:
      !(b.elem i [
        8
        9
        10
        12
        13
      ])
    ) (b.genList (j: j + 1) 31)
  );
  codes = [
    "\\\\"
    "\\\""
    "\\b"
    "\\t"
    "\\n"
    "\\f"
    "\\r"
  ]
  ++ controls;
  raw = map (c: b.fromJSON ("\"" + c + "\"")) codes;
  # Mask escaped backslashes and quotes together before looking for boundaries.
  marks = map (i: b.elemAt raw i) [
    7
    8
  ];
  mask = b.replaceStrings (b.genList (i: b.elemAt codes i) 2) marks;
  decode = b.replaceStrings (marks ++ b.tail (b.tail codes)) raw;
in
group:
if group == "freeform" then
  [ ]
else
  let
    len = b.stringLength group;
  in
  if len < 4 || b.substring 0 2 group != "[\"" || b.substring (len - 2) 2 group != "\"]" then
    null
  else
    let
      body = b.substring 2 (len - 4) group;
      parts = b.split ''","'' (mask body);
      steps = map decode (b.filter b.isString parts);
    in
    if b.concatStringsSep ''","'' (map (b.replaceStrings raw codes) steps) != body then null else steps
