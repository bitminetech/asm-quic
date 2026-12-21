import Expected.QuicOnAckX86RecordImage
import Proofs.QuicOnAckRecordLink
import Proofs.QuicOnAckX86Launch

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

variable {slots : List (Nat × Address)} {k : Pass} {i : Address} {q : Request}

def recordSlots (slots : List (Nat × Address)) (i : Address) :=
  (recordInOffset os.profile,i)::slots

structure AtRecord (a : Invocation os) (m : Bytes) (slots : List (Nat × Address)) (k : Pass) (i : Address) (s : Cpu) : Prop
    extends Launched a m (recordSlots (os := os) slots i) k.call s where
  conn : s.regs.rdi = a.b.connection
  arg : s.regs.rsi = recordIn os.profile a.b
  out : s.regs.rdx = recordOut os.profile a.b

theorem enterRecord (e : Loaded l a) (z : RecordImage a) (h : Active a q s (callOffset k.call))
    (bank : Installed os.profile a.b m (bytes s.mem) (recordSlots (os := os) slots i))
    (conn : s.regs.rdi = a.b.connection)
    (arg : s.regs.rsi = recordIn os.profile a.b)
    (out : s.regs.rdx = recordOut os.profile a.b) :
    let t := invoke a.b k.call s
    Path engine os.profile a.b [callEvent os.profile a.b k.call] s t ∧ AtRecord a m slots k i t := by
  intro t
  have can : canonical (a.b.child k.call.kind) = true := by
    rw [show k.call.kind = .recordAt by cases k <;> rfl]
    exact (z.executable _ (by simp [recordText,Region.Contains])).2
  have start := launch k.call e h bank can
  exact ⟨start.1,start.2,conn,arg,out⟩

open Quic.StreamFree.Registered (wordAt)

theorem AtRecord.input (h : AtRecord a m slots k i s) (e : Loaded l a) :
    RecordAt.X86_64.inputWords s = recordInput a.b m i := by
  have g := e.geometry
  have fit := subvalid g.scratch g.recordInHit
  have field (d : Nat) (ok : d+8 ≤ 2520) :
      s.mem.readSize .q (a.b.connection + BitVec.ofNat 64 d) =
        wordAt m (a.b.connection + BitVec.ofNat 64 d) :=
    (Quic.TPWrite.X86_64.read_word _ _ (subvalid g.state (g.connHit ok (by decide)))).trans (h.bank.field g ok)
  unfold RecordAt.X86_64.inputWords recordInput
  rw [h.conn,h.arg]
  refine inputEq ?_ ?_ ?_ ?_
  · exact field 2192 (by decide)
  · exact field 2200 (by decide)
  · exact field 2208 (by decide)
  · exact (Quic.TPWrite.X86_64.read_word _ _ fit).trans (h.bank.value _ _ List.mem_cons_self)

theorem recordTarget (k : Pass) (e : Loaded l a) :
    (a.calls (k.call.index os.profile)).actualEntry = a.b.child .recordAt := by
  rw [← k.call.target e.located]
  cases k <;> rfl

end Quic.OnAck.X86_64
