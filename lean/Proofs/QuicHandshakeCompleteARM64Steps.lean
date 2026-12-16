import Expected.QuicHandshakeCompleteARM64Invocation
import Proofs.QuicHandshakeCompleteARM64Fetch

namespace Quic.HandshakeComplete.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

theorem wrapperAt {base : BitVec 64} {s u t : State} {events}
    (i : Fin words.length) (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (eval : (program base).evalInst (instruction i) s = u)
    (tail : Steps base events u t) : Steps base (observe base i.val s :: events) s t := by
  apply Steps.wrapper pc _ tail
  rw [← eval]
  apply Step.exec running
  rw [pc]
  exact fetch_instruction loaded i

theorem Steps.append {base : Address} {s u t : State} {xs ys}
    (left : Steps base xs s u) (right : Steps base ys u t) : Steps base (xs ++ ys) s t := by
  induction left with
  | stop => exact right
  | wrapper pc step _ ih =>
    exact .wrapper pc step (ih right)

end Quic.HandshakeComplete.Machine.ARM64
