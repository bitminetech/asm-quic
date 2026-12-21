import Proofs.QuicOnAckX86PrepareTidy
import Expected.QuicOnAckX86TidyEnv

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.TPWrite.X86_64 (read_word)
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : Cpu}

structure TidyStart (a : Invocation os) (r : Ring) (n : Nat) (m : Bytes)
    (slots : List (Nat × Address)) (s : Cpu) : Prop extends Launched a m slots .tidy s where
  metadata : s.regs.rdi = a.b.connection+2200
  records : s.regs.rsi = recordBase a.b r
  shape : RingView a.b m r n
  headValid : r.head < r.capacity

variable {q : Request}

theorem enterTidy (e : Loaded l a) (z : TidyEnv a) (h : Active a q s (callOffset .tidy))
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (args : TidyRegs a r s) (shape : RingView a.b m r n) (headValid : r.head < r.capacity) :
    let t := invoke a.b .tidy s
    Path engine os.profile a.b [callEvent os.profile a.b .tidy] s t ∧ TidyStart a r n m slots t := by
  intro t
  have can : canonical (a.b.child Call.tidy.kind) = true := by
    exact (z.executable _ (by
      change (a.b.child .tidy).toNat ≤ _ ∧ _ < (a.b.child .tidy).toNat+66
      exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide)⟩)).2
  have start := launch .tidy e h bank can
  exact ⟨start.1,start.2,args.metadata,args.records,shape,headValid⟩

end Quic.OnAck.X86_64
