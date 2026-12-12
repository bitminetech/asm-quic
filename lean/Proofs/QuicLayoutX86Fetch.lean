import Expected.QuicLayoutX86

namespace Quic.Layout.X86_64

open X86 Quic.Baseline

def offsets : List Nat :=
  [0, 5, 11, 18, 24, 27, 34, 40, 45, 51, 55, 59, 61, 65, 71, 75, 78, 84, 91, 97, 101,
   104, 110, 117, 123, 127, 134, 140, 150, 153, 159, 163, 166, 172, 176, 182, 186, 189,
   195, 198, 204, 208, 214, 224, 228, 234, 238, 240, 244, 246, 254, 256, 264, 266, 277,
   279, 286, 290, 292, 298, 300, 307, 314, 321, 326, 330, 334, 337, 345, 349, 353, 355,
   356, 361, 362, 367]

def layoutInstruction : Op → Bool
  | .mov .q _ _ | .mov .d (.reg .rax) (.imm _)
  | .bin .cmp .q _ _ | .bin .test .q (.reg _) (.reg _)
  | .bin .add .q (.reg _) (.imm _) | .bin .and .q (.reg _) (.imm _)
  | .bin .xor .d (.reg .rax) (.reg .rax)
  | .imulr .q _ (.reg _) (some _) | .lea .q _ _
  | .jcc _ _ | .ret => true
  | _ => false

theorem decode_complete :
    (offsets.zip (offsets.tail ++ [Registered.x86Image.length])).all
      (fun (here, next) => match decode (Registered.x86Image.drop here) with
        | some i => layoutInstruction i.op && (here + i.len == next)
        | none => false) = true := by decide +kernel

theorem fetchAt {base : Address} {s : Cpu} {offset : Nat}
    (loaded : memoryImage base s.mem = Registered.x86Image)
    (pc : s.rip = base + BitVec.ofNat 64 offset) (bound : offset < 2^64) :
    fetch base s = decode (Registered.x86Image.drop offset) := by
  unfold fetch
  have cancel : s.rip - base = BitVec.ofNat 64 offset := by rw [pc]; bv_omega
  rw [cancel, loaded, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem fetched_deterministic {base : Address} {s t u : Cpu} {a b}
    (one : Fetched base s a t) (two : Fetched base s b u) : a = b ∧ t = u := by
  induction one generalizing b u with
  | ret run fetch ret =>
    cases two with
    | ret _ again _ => cases Option.some.inj (fetch.symm.trans again); exact ⟨rfl, rfl⟩
    | next _ again onward _ =>
      cases Option.some.inj (fetch.symm.trans again)
      exact (onward ret).elim
  | next run fetch onward rest ih =>
    cases two with
    | ret _ again ret =>
      cases Option.some.inj (fetch.symm.trans again)
      exact (onward ret).elim
    | next _ again _ tail =>
      cases Option.some.inj (fetch.symm.trans again)
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

end Quic.Layout.X86_64
