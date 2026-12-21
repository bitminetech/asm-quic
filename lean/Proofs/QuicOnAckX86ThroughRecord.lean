import Proofs.QuicOnAckX86RecordBack

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


def recordRoute (α : Type) (a : Invocation os) (k : Pass) :
    List (Observation (Sum SpaceLog (Sum RecordLog α))) :=
  [Observation.step (callEvent os.profile a.b k.call),.nested .recordAt (.inr (.inl (recordTrace os.profile a.b k)))]

theorem lookupRecord (e : Loaded l a) (z : RecordImage a) (rest : Children Cpu)
    {q : Request} {m : Bytes} {slots : List (Nat × Address)} (k : Pass)
    {i : Address} (scan : Scannable a.b m i)
    (act : Active a q s (callOffset k.call))
    (bank : Installed os.profile a.b m (bytes s.mem) (recordSlots (os := os) slots i))
    (fresh : ∀ d ∈ slots.map Prod.fst, 88+8 ≤ d ∨ d+8 ≤ 88)
    (conn : s.regs.rdi = a.b.connection)
    (arg : s.regs.rsi = (recordIn os.profile a.b))
    (out : s.regs.rdx = (recordOut os.profile a.b)) :
    ∃ t, Route engine os.profile a.b (spaceChildren a (recordChildren a rest)) (recordRoute rest.Log a k) s t ∧
      Active a q t (callOffset k.call + 5) ∧
      Installed os.profile a.b m (bytes t.mem) ((88,(recordInput a.b m i).word)::slots) := by
  obtain ⟨edge,child⟩ := enterRecord (k := k) e z act bank conn arg out
  obtain ⟨t,call,ev⟩ := child.run e z scan rest
  exact ⟨t,.append (.block edge (callScope e k.call)) call,recordBack act e fresh child ev⟩

end Quic.OnAck.X86_64
