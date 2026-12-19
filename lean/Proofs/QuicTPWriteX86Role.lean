import Proofs.QuicTPWriteX86Source

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def roleLog (b : Buffers) : List Event :=
  [⟨b.entry+554,3,[]⟩,⟨b.entry+557,5,[(.read,b.connection+16,8)]⟩,⟨b.entry+562,2,[]⟩]

theorem Cursor.role {m₀ : Bytes} (h : Cursor a m xs 554 s)
    (e : Loaded l a) (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀) :
    ∃ t, Runs a (roleLog a.b) s t ∧ Scoped os.profile a.b (roleLog a.b) ∧
      Cursor a m xs (if x.server then 564 else 596) t ∧ t.regs.rax = dest a.b xs.length := by
  have g := e.geometry
  have w := input.roleWord g (initial.compose h.data.stable)
  have scope : Scoped os.profile a.b (roleLog a.b) := by
    unfold roleLog
    refine Scoped.cons (g.observed (d := 554) (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 557) (by rw [size os];decide) (by decide) (singleAccess w.scope)) ?_
    refine Scoped.cons (g.observed (d := 562) (by rw [size os];decide) (by decide) noAccess) ?_
    exact Scoped.empty

  let u := op4889f8 s
  have p : At a u 557 := by
    refine ⟨?_,h.pc.live,h.pc.frame⟩
    change s.rip + 3 = _
    rw [h.pc.pc,BitVec.add_assoc];rfl
  let v := op48837b1000 u
  have q : At a v 562 := by
    refine ⟨?_,p.live,p.frame⟩
    change u.rip + 5 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have jump : v.rip+2+32 = a.b.entry + BitVec.ofNat 64 596 := by
    rw [q.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (v.rip+2+32) = true := by
    rw [jump];exact canonicalAt e (by decide)
  have flag : Cc.e.eval v.flags = !x.server := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) (Value.trunc .q 0) s.flags) = _
    rw [h.carry.connection,read_word _ _ w.fit,w.value]
    cases x.server <;> rfl
  let t := op7420 v
  have steps : Runs a (roleLog a.b) s t := by
    have r := (site138 e h.pc).append ((site139 e p).append (site140 e q))
    change Runs a _ s (op7420 v) at r
    have here : (op48837b1000 u).rip = _ := q.pc
    simp [observe,Ea.addr,Ea.offset,Regs.get,h.pc.pc,p.pc,here] at r
    rw [roleLog,← h.carry.connection]
    exact r
  refine ⟨t,steps,scope,?_⟩
  cases role : x.server
  · have exactPC : t = {v with rip := v.rip+2+32} := by
      simp only [t,op7420,flag,role,Bool.not_false,if_true,Cpu.setRipChecked,canon]
    rw [exactPC]
    exact ⟨⟨⟨jump,q.live,q.frame⟩,h.data,h.carry.next rfl (by intro j hj;rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl),h.dst,h.sp⟩,h.dst⟩
  · have exactPC : t = {v with rip := v.rip+2} := by
      simp [t,op7420,flag,role]
    rw [exactPC]
    have fall : v.rip+2 = a.b.entry + BitVec.ofNat 64 564 := by
      rw [q.pc,BitVec.add_assoc];rfl
    exact ⟨⟨⟨fall,q.live,q.frame⟩,h.data,h.carry.next rfl (by intro j hj;rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl),h.dst,h.sp⟩,h.dst⟩

end Quic.TPWrite.X86_64
