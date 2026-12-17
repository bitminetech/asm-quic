import Proofs.QuicShellSockaddrRISCV64
import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitRISCV64Row
import Proofs.QuicShellWaitFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.WaitProof
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}




open Quic.ShellWait (delay)




open Quic.ShellWait (Resources)




open Quic.ShellSockaddr.RISCV64 (read patch patchLookup patchOutside)




def vrow (p : Key) (i : Nat) := plus (p.frame .wait .linuxRV) (112 + 8 * i)

theorem address (e : Loaded c l p s) {w : Resources} (input : Wait.Inputs (model c) p s w)
    {us i : Nat} (h : Loop c p s w us i 138 u) (lt : i < w.sockets.length)
    (data : u.regs.get? .x5 = some w.sockets[i]) :
    ∃ t, Segment (engine c p) p.ret u (((Wait.slotPlan p i .linuxRV).drop 4).take 3) t ∧
      Loop c p s w us i 148 t ∧ t.regs.get? .x5 = some w.sockets[i] ∧
      t.regs.get? .x6 = some (vrow p i) := by
  let idx := BitVec.ofNat 64 i
  let n := BitVec.ofNat 64 w.sockets.length
  let frame := p.frame .wait .linuxRV
  obtain ⟨seg1,at1⟩ := step138 e h.toAt frame h.sp
  let t1 := update p u 138 4 .x6 (frame+112)
  have r2at1 : t1.regs.get? .x2 = some frame :=
    (updateOther p u 138 4 .x6 .x2 (frame+112) (by decide) (by decide) (by decide)).trans h.sp
  have r9at1 : t1.regs.get? .x9 = some p.arg :=
    (updateOther p u 138 4 .x6 .x9 (frame+112) (by decide) (by decide) (by decide)).trans h.arg
  have r19at1 : t1.regs.get? .x19 = some n :=
    (updateOther p u 138 4 .x6 .x19 (frame+112) (by decide) (by decide) (by decide)).trans h.count
  have r20at1 : t1.regs.get? .x20 = some idx :=
    (updateOther p u 138 4 .x6 .x20 (frame+112) (by decide) (by decide) (by decide)).trans h.idx
  have r5at1 : t1.regs.get? .x5 = some w.sockets[i] :=
    (updateOther p u 138 4 .x6 .x5 (frame+112) (by decide) (by decide) (by decide)).trans data
  have r6at1 : t1.regs.get? .x6 = some (frame+112) :=
    updateHit p u 138 4 .x6 (frame+112) (by decide)
  obtain ⟨seg2,at2⟩ := step142 e at1 idx r20at1
  let t2 := update p t1 142 4 .x7 (idx <<< 3)
  have r2at2 : t2.regs.get? .x2 = some frame :=
    (updateOther p t1 142 4 .x7 .x2 (idx <<< 3) (by decide) (by decide) (by decide)).trans r2at1
  have r9at2 : t2.regs.get? .x9 = some p.arg :=
    (updateOther p t1 142 4 .x7 .x9 (idx <<< 3) (by decide) (by decide) (by decide)).trans r9at1
  have r19at2 : t2.regs.get? .x19 = some n :=
    (updateOther p t1 142 4 .x7 .x19 (idx <<< 3) (by decide) (by decide) (by decide)).trans r19at1
  have r20at2 : t2.regs.get? .x20 = some idx :=
    (updateOther p t1 142 4 .x7 .x20 (idx <<< 3) (by decide) (by decide) (by decide)).trans r20at1
  have r5at2 : t2.regs.get? .x5 = some w.sockets[i] :=
    (updateOther p t1 142 4 .x7 .x5 (idx <<< 3) (by decide) (by decide) (by decide)).trans r5at1
  have r6at2 : t2.regs.get? .x6 = some (frame+112) :=
    (updateOther p t1 142 4 .x7 .x6 (idx <<< 3) (by decide) (by decide) (by decide)).trans r6at1
  have r7at2 : t2.regs.get? .x7 = some (idx <<< 3) :=
    updateHit p t1 142 4 .x7 (idx <<< 3) (by decide)
  obtain ⟨seg3,at3⟩ := step146 e at2 (frame+112) r6at2 (idx <<< 3) r7at2
  let t3 := update p t2 146 2 .x6 (frame+112+(idx <<< 3))
  have r2at3 : t3.regs.get? .x2 = some frame :=
    (updateOther p t2 146 2 .x6 .x2 (frame+112+(idx <<< 3)) (by decide) (by decide) (by decide)).trans r2at2
  have r9at3 : t3.regs.get? .x9 = some p.arg :=
    (updateOther p t2 146 2 .x6 .x9 (frame+112+(idx <<< 3)) (by decide) (by decide) (by decide)).trans r9at2
  have r19at3 : t3.regs.get? .x19 = some n :=
    (updateOther p t2 146 2 .x6 .x19 (frame+112+(idx <<< 3)) (by decide) (by decide) (by decide)).trans r19at2
  have r20at3 : t3.regs.get? .x20 = some idx :=
    (updateOther p t2 146 2 .x6 .x20 (frame+112+(idx <<< 3)) (by decide) (by decide) (by decide)).trans r20at2
  have r5at3 : t3.regs.get? .x5 = some w.sockets[i] :=
    (updateOther p t2 146 2 .x6 .x5 (frame+112+(idx <<< 3)) (by decide) (by decide) (by decide)).trans r5at2
  have r6at3 : t3.regs.get? .x6 = some (frame+112+(idx <<< 3)) :=
    updateHit p t2 146 2 .x6 (frame+112+(idx <<< 3)) (by decide)
  refine ⟨t3,(seg1.append (seg2.append (seg3))),⟨at3,r9at3,⟨h.timed.1,h.timed.2⟩,r19at3,r20at3,?_⟩,r5at3,?_⟩
  · intro j hj hj';exact h.rows j hj hj'
  · rw [r6at3]
    have bound : i < 4 := Nat.lt_of_lt_of_le lt input.permitted.1
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> simp [vrow,frame,idx,plus,BitVec.add_assoc]

def written (c : Layout) (p : Key) (t : RAMMachine) (off d : Nat) (v : Word) :=
  put (four (stage p t off 4) (plus c.stack d) v) .PC (plus p.entry (off+4))

theorem writeOther (c : Layout) (p : Key) (t : RAMMachine) (off d : Nat) (v : Word)
    (q : Register) (hp : q ≠ .PC) (hn : q ≠ .nextPC) :
    (written c p t off d v).regs.get? q = t.regs.get? q := by
  rw [written,read_put_other _ _ _ _ hp,fourRegs,stage,read_put_other _ _ _ _ hn]

theorem step148 (e : Loaded c l p s) (f : At c p s t 13 148) (i : Nat) (hi : i < 4)
    (addr : t.regs.get? .x6 = some (vrow p i)) (x : Word) (hx : t.regs.get? .x5 = some x) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 148 4 (.frame .write (112+8 * i) 4)]
      (written c p t 148 (112+8 * i) x) ∧ At c p s (written c p t 148 (112+8 * i) x) 13 152 := by
  let a := stage p t 148 4
  let z := four a (plus c.stack (112+8 * i)) x
  have fa := f.toSaved.nextPC 148 4
  have fz : Saved c p s z 13 := Saved.four e fa (by omega) (by omega) x
  have base : vrow p i+0 = plus (p.frame .wait .linuxRV) (112+8 * i) := by
    rw [show 112+8 * i = (112+8 * i)+0 by omega]
    simp [vrow,plus,BitVec.add_assoc,BitVec.ofNat_add]
  have effect : (executeSite (.STORE (0,r 5,r 6,4))).run a = .ok (.Retire_Success ()) z :=
    storeEff e fa.stable (112+8 * i) (by omega) (by omega) (by omega) (r 5) _ _ 0 base
      (read5 a x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx))
      (read6 a _ ((read_put_other _ .nextPC .x6 _ (by decide)).trans addr))
  have npc : z.regs.get? .nextPC = some (plus p.entry 152) := by
    unfold z;rw [fourRegs];exact read_put _ _ _
  have event : observe .wait p t = some ⟨plus p.entry 148,4,[(.write,plus (p.frame .wait .linuxRV) (112+8 * i),4)]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt p.entry 148 (by decide)]
    change (do let a ← t.regs.get? .x6
               pure (⟨plus p.entry 148,4,[(.write,a+0,4)]⟩ : Event)) = _
    rw [addr]
    change some (⟨plus p.entry 148,4,[(.write,vrow p i+0,4)]⟩ : Event) = _
    rw [base]
  refine ⟨cpuStep e (by decide) f.pc (by decide) event
    (retireAt e f.stable f.pc (by decide) (decoded148 e f) effect npc) (.nil _),
    ⟨fz.putReg .PC _ (by decide),read_put _ _ _,?_⟩⟩
  exact (writeOther c p t 148 (112+8 * i) x .x2 (by decide) (by decide)).trans f.sp

theorem step154 (e : Loaded c l p s) (f : At c p s t 13 154) (i : Nat) (hi : i < 4)
    (addr : t.regs.get? .x6 = some (vrow p i)) (x : Word) (hx : t.regs.get? .x7 = some x) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 154 4 (.frame .write (116+8 * i) 4)]
      (written c p t 154 (116+8 * i) x) ∧ At c p s (written c p t 154 (116+8 * i) x) 13 158 := by
  let a := stage p t 154 4
  let z := four a (plus c.stack (116+8 * i)) x
  have fa := f.toSaved.nextPC 154 4
  have fz : Saved c p s z 13 := Saved.four e fa (by omega) (by omega) x
  have base : vrow p i+4 = plus (p.frame .wait .linuxRV) (116+8 * i) := by
    rw [show 116+8 * i = (112+8 * i)+4 by omega]
    simp [vrow,plus,BitVec.add_assoc,BitVec.ofNat_add]
  have effect : (executeSite (.STORE (4,r 7,r 6,4))).run a = .ok (.Retire_Success ()) z :=
    storeEff e fa.stable (116+8 * i) (by omega) (by omega) (by omega) (r 7) _ _ 4 base
      (read7 a x ((read_put_other _ .nextPC .x7 _ (by decide)).trans hx))
      (read6 a _ ((read_put_other _ .nextPC .x6 _ (by decide)).trans addr))
  have npc : z.regs.get? .nextPC = some (plus p.entry 158) := by
    unfold z;rw [fourRegs];exact read_put _ _ _
  have event : observe .wait p t = some ⟨plus p.entry 154,4,[(.write,plus (p.frame .wait .linuxRV) (116+8 * i),4)]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt p.entry 154 (by decide)]
    change (do let a ← t.regs.get? .x6
               pure (⟨plus p.entry 154,4,[(.write,a+4,4)]⟩ : Event)) = _
    rw [addr]
    change some (⟨plus p.entry 154,4,[(.write,vrow p i+4,4)]⟩ : Event) = _
    rw [base]
  refine ⟨cpuStep e (by decide) f.pc (by decide) event
    (retireAt e f.stable f.pc (by decide) (decoded154 e f) effect npc) (.nil _),
    ⟨fz.putReg .PC _ (by decide),read_put _ _ _,?_⟩⟩
  exact (writeOther c p t 154 (116+8 * i) x .x2 (by decide) (by decide)).trans f.sp

end Quic.ShellTime.RISCV64.WaitProof
