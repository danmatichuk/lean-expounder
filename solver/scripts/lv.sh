# lv.sh TAG NAME..: the levels of the type binders of a solved declaration, type then value
T=$1; shift; for n in "$@"; do echo "$n: $(H=2 bash shw.sh $T 90000 "$n" 2>/dev/null | sed 's/^:=/ |/' | grep -o "pi Sort [0-9$+]*[0-9]\|lam Sort [0-9$+]*[0-9]\|^ |\|Exists.{[^}]*} Sort\|Set.{[^}]*}" | grep -v Set | tr '\n' ',' | sed 's/ Sort//g; s/pi /p/g; s/lam /l/g' | cut -c1-${W:-240})"; done
