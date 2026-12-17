import Proofs.QuicShellClockX86Reply

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model Reply destination area)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


open Quic.ShellClock (Bytes)
variable {port : Port} {xs ys : Bytes}

theorem entropyPrefix (g : Geometry .clock (profile os) p) (len : xs.length+n = 32)
    (pos : 0 < n) (dst : destination os t port = Clock.remaining p xs.length n)
    (r : Reply os p t port (.delivered ys) u)
    (prior : ∀ i (hi : i < xs.length), t.mem.read (plus p.arg (16+i)) = xs[i]) :
    u.mem.readSize .q p.arg = t.mem.readSize .q p.arg ∧
    u.mem.readSize .q (p.arg+8) = t.mem.readSize .q (p.arg+8) ∧
    ∀ i (hi : i < (xs ++ ys).length), u.mem.read (plus p.arg (16+i)) = (xs ++ ys)[i] := by
  have earlier (j : Nat) (hj : j < 16+xs.length) :
      ¬ (area os p (plus p.arg j) ∨
        Clock.touched (destination os t port) (.delivered ys) (plus p.arg j)) := by
    rintro (a|a)
    · exact g.apart _ (Clock.inBuffer g (by omega)) a.2.1
    · have hit := Clock.touchedInside r.written a
      rw [dst] at hit
      exact Clock.past g (Nat.le_of_eq len) pos hj hit
  refine ⟨MemoryFrame.read64 (replyFrame r) _ ?_,MemoryFrame.read64 (replyFrame r) _ ?_,?_⟩
  · intro i hi
    exact earlier i (by omega)
  · intro i hi
    have step : p.arg+8+BitVec.ofNat 64 i = plus p.arg (8+i) := by
      rw [plus,BitVec.ofNat_add,BitVec.add_assoc];rfl
    rw [step];exact earlier _ (by omega)
  · have w := r.written
    change ys.length ≤ (destination os t port).size ∧ (∀ j (hj : j < ys.length),
      u.mem.read (plus (destination os t port).base j) = ys[j]) at w
    rw [dst] at w
    have data := Clock.join (p := p) (xs := xs) (ys := ys) (read := fun v => some (u.mem.read v))
      (fun i hi => congrArg some (((replyFrame r) _ (earlier (16+i) (by omega))).trans (prior i hi)))
      (fun i hi => congrArg some (w.2 i hi))
    exact fun i hi => Option.some.inj (data i hi)

end Quic.ShellTime.X86_64
