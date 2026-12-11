# Sourced by each ISA replay after the fetched call closure is built.
range_remove_registration() {
  local isa=$1 suffix=$2 namespace=$3
  local expected="Expected/QuicRangeRemove${suffix}Baseline"
  local provider="Proofs/QuicRangeRemove${suffix}Baseline"
  local prefix="Quic.RangeRemove.$namespace"
  local closure="$trusted/range-remove-baseline-expected-a281971/source.tar"
  printf '%s  %s\n' 9e7e33b13145c6c746e8f44525967c6623fa9ca6fb5a25b11cbfb763cf136279 "$closure" |
    sha256sum -c
  tar -xf "$closure" -C "$fresh"
  cp "$repo/lean/Proofs/QuicPut24Contract.lean" "$fresh/lean/Proofs/"
  cp "$repo/lean/Proofs/QuicRangeRemoveBaseline.lean" "$fresh/lean/Proofs/"
  cp "$repo/lean/$provider.lean" "$fresh/lean/Proofs/"
  local mod
  for mod in Proofs/Baseline Expected/QuicPut24Contract Expected/QuicRangeRemoveBaseline \
      "$expected" Proofs/QuicPut24Contract Proofs/QuicRangeRemoveBaseline "$provider"; do
    "$lean_bin/lean" --trust=0 -s 262144 -o "$fresh/oleans/$mod.olean" "$mod.lean"
  done

  local profiles
  case "$isa" in
    arm64) profiles=(linux:linuxArm windows:windowsArm macos:macosArm) ;;
    x86_64) profiles=(linux:linuxX86 windows:windowsX86 macos:macosX86) ;;
    riscv64) profiles=(linux:linuxRV) ;;
  esac

  printf 'import %s\n' "${expected//\//.}" > Registration.lean
  local row os profile title model
  for row in "${profiles[@]}"; do
    os=${row%:*}
    profile=${row#*:}
    case "$os" in
      linux) title=Linux ;;
      windows) title=Windows ;;
      macos) title=Macos ;;
    esac
    "$lean_bin/lean" --trust=0 --run "$checker" "${provider//\//.}" "${expected//\//.}" \
      "$prefix.${os}_equal" "$prefix.${title}Expected" | sed -n '/^PASS /p'
    model="$prefix.registered"
    if [[ "$isa" != riscv64 ]]; then
      model="($model .$os)"
    fi
    cat >> Registration.lean <<LEAN
#eval IO.FS.writeFile "$os-$isa.registration" (reprStr (
  (Quic.RangeRemove.Registered.linkedEntry .$profile).toNat,
  let site := Quic.RangeRemove.Registered.site .$profile
  (site.displacement, site.call.map UInt8.toNat, site.continuation.map UInt8.toNat),
  ($prefix.ordinary 0).map BitVec.toNat))
#eval IO.FS.writeBinFile "$os-$isa.image" ⟨$model.image.toArray⟩
LEAN
  done
  "$lean_bin/lean" --trust=0 Registration.lean
  "$lean_bin/leanchecker" --fresh "${provider//\//.}"
  for row in "${profiles[@]}"; do
    os=${row%:*}
    cmp "$os-$isa.image" "$trusted/range-remove-images-702a758/$isa.bin"
    if [[ -n "${RANGE_REMOVE_REGISTRATION_DIR:-}" ]]; then
      cp "$os-$isa.registration" "$os-$isa.image" "$RANGE_REMOVE_REGISTRATION_DIR/"
    fi
  done
  if [[ -n "${RANGE_REMOVE_REGISTRATION_DIR:-}" ]]; then
    (
      cd "$fresh/oleans"
      local candidate=(Proofs/QuicPut24Contract.olean Proofs/QuicRangeRemove*.olean)
      if [[ "$isa" == riscv64 ]]; then
        candidate+=(Proofs/RISCV64LinuxRAM.olean Proofs/RISCV64StableRAM.olean Proofs/RISCV64WordRAM.olean)
      fi
      tar -czf "$RANGE_REMOVE_REGISTRATION_DIR/$isa-proposal.tar.gz" "${candidate[@]}"
    )
  fi
  printf 'PASS registered %s baseline image, theorem statements and fresh kernel replay\n' "$isa"
}
