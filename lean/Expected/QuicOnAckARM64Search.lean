import Models.QuicOnAckARM64

namespace Quic.OnAck.ARM64

open Arm64

/-- From either linked scan header, execute all authorized range comparisons
through the first match or the exhausted exit. -/
def RangeSearchExpected : Prop :=
  ∀ (base : Word) (search : Search) (fuel : Nat) (s : State),
    search = historySearch ∨ search = recordSearch →
    s.status = .Running → s.pc = addr base search.entry →
    (∀ k : Fin 9, code base s.mem (search.entry + 4 * k.val)) →
    (reg s search.cursor).toNat + fuel = (reg s 22).toNat →
    (∀ index, (reg s search.cursor).toNat ≤ index → index < (reg s 22).toNat →
      s.mem.canRead (rangeAddress (reg s 21) index) 8 = true ∧
      s.mem.canRead (rangeAddress (reg s 21) index + 8#64) 8 = true) →
    let start := (reg s search.cursor).toNat
    let found := firstRange s.mem (reg s 21) (reg s search.pn) start fuel
    ∃ t events, Fetched (program base) s events t ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      (∀ r, r ≠ search.cursor → r ≠ search.pointer → r ≠ search.start →
        r ≠ search.finish → reg t r = reg s r) ∧
      reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 ∧ reg t search.pn = reg s search.pn ∧
      (reg t search.cursor).toNat = found.elim (reg s 22).toNat (· + 1) ∧
      t.pc = addr base (found.elim search.miss (fun _ => search.entry + 36)) ∧
      events.length ≤ 9 * fuel + 2 ∧
      events.flatMap Prod.snd =
        rangeReads (reg s 21) start (found.elim fuel (fun hit => hit + 1 - start))

end Quic.OnAck.ARM64
