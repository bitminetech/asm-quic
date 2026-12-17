import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitRISCV64Diff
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


theorem Saved.temp (e : Loaded c l p s) (h : Saved c p s t 13)
    {d : Nat} (lo : 112 ≤ d) (hi : d+8 ≤ 176) (v : Word) :
    Saved c p s (patchWord t (plus c.stack d) v) 13 := by
  have good (i : Nat) (bi : i < 8) : transient c p (plus (plus c.stack d) i) := by
    apply scratchRegion e lo hi
    have addr := Quic.HeapAlloc.Registered.offset_nat e.stackValid (d := d) (w := 8) hi (by decide)
    have valid := e.stackValid
    change c.stack.toNat+176 ≤ 2^64 at valid
    change (plus c.stack d).toNat = c.stack.toNat+d at addr
    have ok : (Region.mk (plus c.stack d) 8).Valid := by
      change (plus c.stack d).toNat+8 ≤ 2^64;omega
    exact offset_in ok (show inside (Region.mk (plus c.stack d) 8) (plus c.stack d) 8 from
      ⟨Nat.le_refl _,Nat.le_refl _⟩) bi
  refine ⟨h.stable.write _ _ (fun j hj => (transientChange e (good j hj)).2),?_,?_⟩
  · intro i hi j hj
    rw [patchWord_outside _ _ _ _ ?_]
    · exact h.saved i hi j hj
    intro a ha eq
    exact transientAway e hi hj ((BitVec.eq_of_toNat_eq eq).symm ▸ good a ha)
  · intro x away
    rw [patchWord_outside _ _ _ _ ?_]
    · exact h.frame x away
    intro a ha eq
    exact away ((BitVec.eq_of_toNat_eq eq).symm ▸ (good a ha).1)

def saveTime (c : Layout) (p : Key) (t : RAMMachine) (off d : Nat) (v : Word) :=
  put (patchWord (stage p t off 2) (plus c.stack d) v) .PC (plus p.entry (off+2))

theorem saveOther (c : Layout) (p : Key) (t : RAMMachine) (off d : Nat) (v : Word)
    (q : Register) (hp : q ≠ .PC) (hn : q ≠ .nextPC) :
    (saveTime c p t off d v).regs.get? q = t.regs.get? q := by
  rw [saveTime,read_put_other _ _ _ _ hp,wordRegs,stage,read_put_other _ _ _ _ hn]

theorem step110 (e : Loaded c l p s) (f : At c p s t 13 110) (x : Word)
    (hx : t.regs.get? .x30 = some x) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 110 2 (.frame .write 144 8)]
      (saveTime c p t 110 144 x) ∧ At c p s (saveTime c p t 110 144 x) 13 112 := by
  let a := stage p t 110 2
  let z := patchWord a (plus c.stack 144) x
  have fa := f.toSaved.nextPC 110 2
  have fz : Saved c p s z 13 := Saved.temp e fa (by decide) (by decide) x
  have hsp : a.regs.get? .x2 = some (p.frame .wait .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have grant := e.save a fa.stable 144 (by decide) (by decide)
  have source := read30 a x ((read_put_other _ .nextPC .x30 _ (by decide)).trans hx)
  have effect : (executeSite (.C_SDSP (18,r 30))).run a = .ok (.Retire_Success ()) z := by
    exact run_store_word (r 30) 144 grant (alignedOffset _ _ (stackAlign e.geometry) (by decide))
      _ (read2 _ _ hsp) rfl source
  have npc : z.regs.get? .nextPC = some (plus p.entry 112) := by
    unfold z;rw [wordRegs]; exact read_put _ _ _
  have event : observe .wait p t = some ⟨plus p.entry 110,2,[(.write,plus (p.frame .wait .linuxRV) 144,8)]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt p.entry 110 (by decide)]
    unfold observeAt
    simp only [f.sp];rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) event
    (retireAt e f.stable f.pc (by decide) (decoded110 e f) effect npc) (.nil _),
    ⟨fz.putReg .PC _ (by decide),read_put _ _ _,?_⟩⟩
  exact (saveOther c p t 110 144 x .x2 (by decide) (by decide)).trans f.sp

theorem step112 (e : Loaded c l p s) (f : At c p s t 13 112) (x : Word)
    (hx : t.regs.get? .x31 = some x) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 112 2 (.frame .write 152 8)]
      (saveTime c p t 112 152 x) ∧ At c p s (saveTime c p t 112 152 x) 13 114 := by
  let a := stage p t 112 2
  let z := patchWord a (plus c.stack 152) x
  have fa := f.toSaved.nextPC 112 2
  have fz : Saved c p s z 13 := Saved.temp e fa (by decide) (by decide) x
  have hsp : a.regs.get? .x2 = some (p.frame .wait .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have grant := e.save a fa.stable 152 (by decide) (by decide)
  have source := read31 a x ((read_put_other _ .nextPC .x31 _ (by decide)).trans hx)
  have effect : (executeSite (.C_SDSP (19,r 31))).run a = .ok (.Retire_Success ()) z := by
    exact run_store_word (r 31) 152 grant (alignedOffset _ _ (stackAlign e.geometry) (by decide))
      _ (read2 _ _ hsp) rfl source
  have npc : z.regs.get? .nextPC = some (plus p.entry 114) := by
    unfold z;rw [wordRegs]; exact read_put _ _ _
  have event : observe .wait p t = some ⟨plus p.entry 112,2,[(.write,plus (p.frame .wait .linuxRV) 152,8)]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt p.entry 112 (by decide)]
    unfold observeAt
    simp only [f.sp];rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) event
    (retireAt e f.stable f.pc (by decide) (decoded112 e f) effect npc) (.nil _),
    ⟨fz.putReg .PC _ (by decide),read_put _ _ _,?_⟩⟩
  exact (saveOther c p t 112 152 x .x2 (by decide) (by decide)).trans f.sp

end Quic.ShellTime.RISCV64.WaitProof
