import Proofs.QuicTPReadX86TokenFlag

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


def txLoadLog (b : Buffers) : List Event :=
  [⟨b.entry+1414,7,[(.read,fieldAddr b 2056,8)]⟩,
   ⟨b.entry+1421,7,[(.read,fieldAddr b 2112,8)]⟩,
   ⟨b.entry+1428,2,[]⟩]

theorem txLoadScope (e : Loaded l a) : Scoped os.profile a.b (txLoadLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1414)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,fieldAddr a.b 2056,8))
      (show reads os.profile a.b (fieldAddr a.b 2056) 8 from
        .inl (g.connectionRead (d := 2056) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1421)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,fieldAddr a.b 2112,8))
      (show reads os.profile a.b (fieldAddr a.b 2112) 8 from
        .inl (g.connectionRead (d := 2112) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1428)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem notAbove (x y : Address) (f : Flags) :
    Cc.be.eval (Flags.sub .q x y f) = decide (x.toNat ≤ y.toNat) := by
  have h := unsignedHi x y f
  have eq (f : Flags) : Cc.be.eval f = !Cc.a.eval f := by simp [Cc.eval]
  rw [eq,h]
  apply Bool.eq_iff_iff.mpr
  simp

theorem txLoad (e : Loaded l a) (c : Children Cpu) (h : CommitAt a s 1414)
    (mem : BeforeTx a.b (bytes a.initial.mem) (bytes s.mem) q) :
    ∃ t, Route engine os.profile a.b c ((txLoadLog a.b).map Observation.step) s t ∧
      CommitAt a t (if q.limits.maxData ≤ priorMax a.b (bytes a.initial.mem) then 1437 else 1430) ∧
      t.mem = s.mem ∧ t.regs.rax = BitVec.ofNat 64 q.limits.maxData := by
  have g := e.geometry
  let u := outputOp8 s
  let w := outputOp9 u
  have p1 : u.rip = a.b.entry+1421 := by
    change s.rip+7 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have p2 : w.rip = a.b.entry+1428 := by
    change u.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  have conn : u.regs.rbx = a.b.connection := h.conn
  have path : Path engine os.profile a.b (txLoadLog a.b) s (outputOp10 w) := by
    have r0 := outputOpStep8 e h.frame h.live h.pc
    have r1 := outputOpStep9 (s := u) e (h.frame.sameMem rfl) h.live p1
    have r2 := outputOpStep10 (s := w) e (h.frame.sameMem rfl) h.live p2
    simpa [observe,h.pc,p1,p2,h.conn,conn,Ea.addr,Ea.offset,Regs.get,Size.bytes,txLoadLog,fieldAddr] using
      (r0.append r1).append r2
  have run := Route.block (c := c) path (txLoadScope e)
  obtain ⟨peer,old⟩ := mem.operands g
  have val : u.regs.rax = BitVec.ofNat 64 q.limits.maxData := by
    change s.mem.readSize .q (s.regs.rbx+2056) = _
    rw [h.conn,read_word _ _ (show (a.b.connection+2056).toNat+8 ≤ 2^64 from g.connectionFit (d := 2056) (by decide))]
    exact peer
  have oldVal : u.mem.readSize .q (u.regs.rbx+2112) = BitVec.ofNat 64 (priorMax a.b (bytes a.initial.mem)) := by
    rw [conn,read_word _ _ (show (a.b.connection+2112).toNat+8 ≤ 2^64 from g.connectionFit (d := 2112) (by decide))]
    exact old
  have flag : Cc.be.eval w.flags = decide (q.limits.maxData ≤ priorMax a.b (bytes a.initial.mem)) := by
    change Cc.be.eval (Flags.sub .q u.regs.rax (u.mem.readSize .q (u.regs.rbx+2112)) u.flags) = _
    have bd : priorMax a.b (bytes a.initial.mem) < 2^64 := tx_bound _
    rw [notAbove,val,oldVal,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt mem.staged.words.2.2.1,Nat.mod_eq_of_lt bd]
  unfold outputOp10 at run
  rw [flag] at run
  by_cases le : q.limits.maxData ≤ priorMax a.b (bytes a.initial.mem)
  · simp only [decide_eq_true_eq,if_pos le] at run ⊢
    have target : w.rip + 2 + 7 = a.b.entry + 1437 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1437) = true :=
      (e.executable _ (g.site (d := 1437) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.df,h.ambient,h.bank⟩,rfl,val⟩
  · simp only [decide_eq_true_eq,if_neg le] at run ⊢
    have target : w.rip + 2 = a.b.entry + 1430 := by rw [p2,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.df,h.ambient,h.bank⟩,rfl,val⟩

end Quic.TPRead.X86_64
