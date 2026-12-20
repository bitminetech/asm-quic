import Proofs.QuicStreamOutRISCV64DeleteEffect

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

open Quic.StreamFree.Registered (wordAt)


variable {q : Quic.StreamOut.State}

private theorem retained {u t : RAMMachine} (f : CallFrame a u)
    (live : ResidentFrame a.footprint u t) : CallFrame a t := by
  refine ⟨fun r hr => (f.regs r hr).trans (live.regs r fun scratch => hr (.inl (.inl scratch))),
    fun i hi => (f.ram i hi).trans (live.ram i hi),f.retains.trans live.retains,?_⟩
  intro reg saved ready
  have stable : ¬ ScratchRegister reg := by
    simp at saved
    rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ScratchRegister]
  rw [← live.regs reg stable]
  exact f.present reg saved ready

private theorem preservedWord {u t : RAMMachine} {j : Nat} {v : Address}
    (live : ResidentFrame a.footprint u t) (w : HasWord u j v)
    (stable : ¬ ScratchRegister (xreg j)) : HasWord t j v := by
  unfold HasWord at *
  rw [← live.regs _ stable]
  exact w

theorem BeforeDelete.run (pre : BeforeDelete l a m n s) (e : Loaded l a) (z : RemoveImage a)
    (rest : Children RAMMachine) (data : LossImage a.b (wordAt m) q.losses)
    (pos : 0 < q.losses.count) (fit : q.losses.count ≤ 4) :
    let u := callStep l.actualEntry (callOffset .remove) (a.b.child (Call.remove).kind) s
    AtDelete a m u →
    ∃ t, (removeChildren a rest).run .remove u t ∧
      (removeChildren a rest).witness .remove u t (.inl (deleteLog a q.losses.count)) ∧
      (∀ v, (removeChildren a rest).run .remove u v → t = v) ∧
      Removed a.b (bytes a u) (bytes a t) ∧ Active l a t 724 n := by
  intro u h
  have act := pre.active
  have grant := h.granted e z
  have log := h.trace (q := q) e data pos fit
  let c := removeContext a u
  have pc0 : u.regs.get? .PC = some (c.addr 0) := by
    simpa [RangesRemove.RISCV64.RunContext.addr,c,removeContext] using h.pc
  have aligned : Sail.BitVec.access (resume a.b .remove) 0 = 0#1 := by
    rw [resume,e.located.entry]
    exact address_aligned e _ (by decide)
  have small : (RangesRemove.RISCV64.count c).toNat ≤ (RangesRemove.RISCV64.capacity c).toNat := by
    rw [h.count (q := q) e data,(h.args e).2];exact fit
  have active : (RangesRemove.RISCV64.index c).toNat < (RangesRemove.RISCV64.count c).toNat := by
    rw [h.count (q := q) e data,(h.args e).1];exact pos
  obtain ⟨t,run,pc,_,live,mem⟩ := RangesRemove.RISCV64.call_ready c _ grant pc0 h.link aligned
    h.list h.arg small active
  have effect := h.effect (q := q) e z data pos fit mem
  refine ⟨t,run,⟨grant,h.pc,h.list,h.arg,log.symm,?_⟩,
    fun _ alt => RangesRemove.RISCV64.schedulerTraceDet run alt,effect,?_⟩
  · rw [← log];exact run
  rw [resume,e.located.entry] at pc
  refine ⟨⟨pc,retained h.frame live⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact preservedWord (a := a) (u := u) live (act.sp.callKeep (by decide))
      (by simp [xreg,ScratchRegister])
  · exact preservedWord (a := a) (u := u) live (act.arena.callKeep (by decide))
      (by simp [xreg,ScratchRegister])
  · exact preservedWord (a := a) (u := u) live (act.packet.callKeep (by decide))
      (by simp [xreg,ScratchRegister])
  · exact preservedWord (a := a) (u := u) live (act.stream.callKeep (by decide))
      (by simp [xreg,ScratchRegister])
  · exact preservedWord (a := a) (u := u) live (act.connection.callKeep (by decide))
      (by simp [xreg,ScratchRegister])
  · exact preservedWord (a := a) (u := u) live (act.cursor.callKeep (by decide))
      (by simp [xreg,ScratchRegister])
  · exact preservedWord (a := a) (u := u) live (act.limit.callKeep (by decide))
      (by simp [xreg,ScratchRegister])
  · exact preservedWord (a := a) (u := u) live (act.slot.callKeep (by decide))
      (by simp [xreg,ScratchRegister])
  · exact preservedWord (a := a) (u := u) live (act.report.callKeep (by decide))
      (by simp [xreg,ScratchRegister])
  · exact preservedWord (a := a) (u := u) live (act.space.callKeep (by decide))
      (by simp [xreg,ScratchRegister])
  · exact preservedWord (a := a) (u := u) live (act.start.callKeep (by decide))
      (by simp [xreg,ScratchRegister])

end Quic.StreamOut.RISCV64
