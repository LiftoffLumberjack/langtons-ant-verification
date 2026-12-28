# Sourced by replay.sh and replay-fast.sh in the same clean build directory.
if [ "$word_mode" = fast ]; then
  compile_module WordCheck -c "$build/WordCheck.c"
  "$CC" -O3 -fPIC -I"$inc" -c "$build/WordCheck.c" -o "$build/WordCheck.o"
  plugin="$build/libWordCheck.$ext"
  echo "Linking Lean-generated word checker"
  "$CC" "$link" -o "$plugin" "$build"/*.o "-Wl,-rpath,$lib" "$lib"/libleanshared*."$ext" "$lib/libInit_shared.$ext"
  for mod in WordEven WordOdd; do
    compile_module "$mod" --plugin="$plugin"
  done
else
  for mod in WordCheck WordEven WordOdd; do compile_module "$mod"; done
fi
for mod in WordSound WordTimes WordRigid WordResult WordSpectrum WordDecode WordAudit; do
  compile_module "$mod"
done
echo 'All 36 modules passed.'
