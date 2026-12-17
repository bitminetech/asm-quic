import Proofs.QuicShellSockaddrRISCV64RAM
import Proofs.QuicShellBindRISCV64Terminal
import Proofs.QuicShellBindFlow

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64.BindProof
open Quic.ShellSockaddr (OS)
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

variable {env : ShellBind.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellBind (Input Replies)
variable {w : Input} {i off : Nat} {fd : Word}

open Quic.ShellSockaddr.RISCV64 (patch executeStore registerWrite virtualWrite4 read)
open Quic.ShellBind (Report)
variable {r : Report} {v : BitVec 32}
set_option linter.unusedSimpArgs false

def storeInt (c : Layout) (u : RAMMachine) (off : Nat) (v : BitVec 32) :=
  patch u (plus c.stack off) (n := 4) v

structure Scratch (off : Nat) : Prop where
  low : 104 ≤ off
  fit : off + 4 ≤ 160

theorem scratchByte (e : Loaded c l p s) (h : Scratch off) (lt : i < 4) :
    c.frame.Contains (plus (plus c.stack off) i) :=
  offset_in e.stackValid (inside_offset e.stackValid (d := off) (w := 4) h.fit (by decide)) lt

theorem intOutside (u : RAMMachine) (c : Layout) (i : Nat)
    (out : ∀ j < 4, i ≠ (plus (plus c.stack off) j).toNat) :
    (storeInt c u off v).mem[i]? = u.mem[i]? := by
  unfold storeInt patch
  simp only [show List.range 4 = [0,1,2,3] from rfl,List.foldl_cons,List.foldl_nil]
  erw [patchRAM_outside _ _ _ _ (out 3 (by decide)),patchRAM_outside _ _ _ _ (out 2 (by decide)),
    patchRAM_outside _ _ _ _ (out 1 (by decide)),patchRAM_outside _ _ _ _ (out 0 (by decide))]

theorem intSaved (h : Scratch off) (e : Loaded c l p s) (f : Saved c p s t 13) :
    Saved c p s (storeInt c t off v) 13 := by
  refine ⟨⟨f.stable.controls,?_,f.stable.resident.trans
    (RetainsRAM.patchList t (plus c.stack off) (List.range 4)
      (fun i => v.extractLsb' (8 * i) 8))⟩,?_,?_⟩
  · intro i hit
    rw [intOutside _ _ _ (fun j hj eq => e.stackSafe _ (scratchByte e h hj) (eq ▸ hit))]
    exact f.stable.protectedBytes i hit
  · intro j hj i hi
    rw [intOutside _ _ _ ?_]
    · exact f.saved j hj i hi
    intro k hk eq
    have same := BitVec.eq_of_toNat_eq eq
    unfold phys plus at same
    rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at same
    have diff := congrArg (fun v : Word => (v-c.stack).toNat) same
    simp only [BitVec.add_comm c.stack,
      BitVec.add_sub_cancel,BitVec.toNat_ofNat] at diff
    have := h.low
    have := h.fit
    omega
  · intro x away
    rw [intOutside t c x.toNat (fun j hj eq => away (.inl (by rw [BitVec.eq_of_toNat_eq eq];exact scratchByte e h hj)))]
    exact f.frame x away

def intAt (c : Layout) (t : RAMMachine) (a : Address) :=
  (mappedBytes (c.snapshot t) a 4).zeroExtend 64

theorem intValue (e : Loaded c l p s) (h : Scratch off) (t : RAMMachine) (v : BitVec 32) :
    intAt c (storeInt c t off v) (plus (p.frame .bind .linuxRV) off) = v.zeroExtend 64 := by
  let a := plus c.stack off
  let m := storeInt c t off v
  have sep (j k : Nat) (hj : j < 4) (hk : k < 4) (hne : j ≠ k) :
      (a + BitVec.ofNat 64 j).toNat ≠ (a + BitVec.ofNat 64 k).toNat := by
    intro eq
    have same := congrArg (fun b : Address => (b-a).toNat) (BitVec.eq_of_toNat_eq eq)
    simp only [BitVec.add_comm a,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at same
    omega
  have byte (i : Nat) (hi : i < 4) :
      (c.snapshot m).byteAt (plus (p.frame .bind .linuxRV) off + BitVec.ofNat 64 i) =
        v.extractLsb' (8 * i) 8 := by
    change read m (c.physical _) = _
    rw [advancePC,e.native.stackMap _ (by have := h.fit;omega),← advancePC]
    change ((patch t a (n := 4) v).mem[(a + BitVec.ofNat 64 i).toNat]?).getD 0 = _
    simp only [patch,show List.range 4 = [0,1,2,3] from rfl,List.foldl_cons,List.foldl_nil]
    have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases4 with rfl|rfl|rfl|rfl
    · erw [patchRAM_outside _ _ _ _ (sep 0 3 (by decide) (by decide) (by decide)),
        patchRAM_outside _ _ _ _ (sep 0 2 (by decide) (by decide) (by decide)),
        patchRAM_outside _ _ _ _ (sep 0 1 (by decide) (by decide) (by decide)),
        patchRAM_at _ (a + BitVec.ofNat 64 0) _]
      rfl
    · erw [patchRAM_outside _ _ _ _ (sep 1 3 (by decide) (by decide) (by decide)),
        patchRAM_outside _ _ _ _ (sep 1 2 (by decide) (by decide) (by decide)),
        patchRAM_at _ (a + BitVec.ofNat 64 1) _]
      rfl
    · erw [patchRAM_outside _ _ _ _ (sep 2 3 (by decide) (by decide) (by decide)),
        patchRAM_at _ (a + BitVec.ofNat 64 2) _]
      rfl
    · erw [patchRAM_at _ (a + BitVec.ofNat 64 3) _]
      rfl
  have first : (c.snapshot m).byteAt (plus (p.frame .bind .linuxRV) off) = v.extractLsb' 0 8 := by
    simpa using byte 0 (by decide)
  unfold intAt
  simp only [mappedBytes,BitVec.add_assoc,BitVec.reduceAdd]
  erw [byte 3 (by decide),byte 2 (by decide),byte 1 (by decide),first]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
  repeat' split
  all_goals
    simp (disch := omega) only [decide_eq_true,Bool.true_and,Nat.reduceMul,Nat.reduceAdd]
    congr 1
    omega

theorem step122 (e : Loaded c l p s) (f : At c p s t 13 122)
    (known : t.regs.get? .x5 = some 1) :
    let v := put (storeInt c (stage p t 122 2) 152 1) .PC (plus p.entry 124)
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 122 2 (.frame .write 152 4)] v ∧
      At c p s v 13 124 := by
  let u := stage p t 122 2
  have fu := f.toSaved.nextPC 122 2
  have fv := intSaved (off := 152) (v := 1) ⟨by decide,by decide⟩ e fu
  have sp : u.regs.get? .x2 = some (p.frame .bind .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have src := read5 u 1 ((read_put_other _ .nextPC .x5 _ (by decide)).trans known)
  have effect : (executeSite (.C_SWSP (38,r 5))).run u =
      .ok (.Retire_Success ()) (storeInt c u 152 1) := by
    change (execute_STORE 152 (r 5) (r 2) 4).run u = _
    refine executeStore _ _ _ (by decide) (by decide) src ?_
    have grant := e.optWrite u fu.stable
    have aligned : (optPtr .linuxRV p).toNat % 4 = 0 := by
      have h := alignedOffset _ 152 (stackAlign e.geometry) (by decide)
      change (p.frame .bind .linuxRV + BitVec.ofNat 64 152).toNat % 4 = 0
      omega
    obtain ⟨status,ms,mp⟩ := e.mstatus
    obtain ⟨mode,trans⟩ := e.mode u fu.stable
    have store := virtualWrite4 grant aligned status mode
      ((fu.stable.controls .mstatus (by decide)).trans ms) mp
      ((fu.stable.controls .cur_privilege (by decide)).trans e.privilege) trans 1
    exact registerWrite (off := 152) _ (read2 _ _ sp) grant store
  have obs : observe .bind p t = some ⟨plus p.entry 122,2,[(.write,plus (p.frame .bind .linuxRV) 152,4)]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 122 (by decide)]
    change (do let x ← t.regs.get? .x2
               pure (⟨plus p.entry 122,2,[(.write,x+152,4)]⟩ : Event)) = _
    rw [f.sp]
    rfl
  have npc : (storeInt c u 152 1).regs.get? .nextPC = some (plus p.entry 124) := read_put t .nextPC _
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded122 e f) effect npc) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (read_put_other _ .PC .x2 _ (by decide)).trans sp

theorem step150 (e : Loaded c l p s) (f : At c p s t 13 150)
    (known : t.regs.get? .x5 = some 4194304) :
    let v := put (storeInt c (stage p t 150 2) 152 4194304) .PC (plus p.entry 152)
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 150 2 (.frame .write 152 4)] v ∧
      At c p s v 13 152 := by
  let u := stage p t 150 2
  have fu := f.toSaved.nextPC 150 2
  have fv := intSaved (off := 152) (v := 4194304) ⟨by decide,by decide⟩ e fu
  have sp : u.regs.get? .x2 = some (p.frame .bind .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have src := read5 u 4194304 ((read_put_other _ .nextPC .x5 _ (by decide)).trans known)
  have effect : (executeSite (.C_SWSP (38,r 5))).run u =
      .ok (.Retire_Success ()) (storeInt c u 152 4194304) := by
    change (execute_STORE 152 (r 5) (r 2) 4).run u = _
    refine executeStore _ _ _ (by decide) (by decide) src ?_
    have grant := e.optWrite u fu.stable
    have aligned : (optPtr .linuxRV p).toNat % 4 = 0 := by
      have h := alignedOffset _ 152 (stackAlign e.geometry) (by decide)
      change (p.frame .bind .linuxRV + BitVec.ofNat 64 152).toNat % 4 = 0
      omega
    obtain ⟨status,ms,mp⟩ := e.mstatus
    obtain ⟨mode,trans⟩ := e.mode u fu.stable
    have store := virtualWrite4 grant aligned status mode
      ((fu.stable.controls .mstatus (by decide)).trans ms) mp
      ((fu.stable.controls .cur_privilege (by decide)).trans e.privilege) trans 4194304
    exact registerWrite (off := 152) _ (read2 _ _ sp) grant store
  have obs : observe .bind p t = some ⟨plus p.entry 150,2,[(.write,plus (p.frame .bind .linuxRV) 152,4)]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 150 (by decide)]
    change (do let x ← t.regs.get? .x2
               pure (⟨plus p.entry 150,2,[(.write,x+152,4)]⟩ : Event)) = _
    rw [f.sp]
    rfl
  have npc : (storeInt c u 152 4194304).regs.get? .nextPC = some (plus p.entry 152) := read_put t .nextPC _
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded150 e f) effect npc) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (read_put_other _ .PC .x2 _ (by decide)).trans sp

theorem step224 (e : Loaded c l p s) (f : At c p s t 13 224)
    (known : t.regs.get? .x5 = some 32) :
    let v := put (storeInt c (stage p t 224 2) 144 32) .PC (plus p.entry 226)
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 224 2 (.frame .write 144 4)] v ∧
      At c p s v 13 226 := by
  let u := stage p t 224 2
  have fu := f.toSaved.nextPC 224 2
  have fv := intSaved (off := 144) (v := 32) ⟨by decide,by decide⟩ e fu
  have sp : u.regs.get? .x2 = some (p.frame .bind .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have src := read5 u 32 ((read_put_other _ .nextPC .x5 _ (by decide)).trans known)
  have effect : (executeSite (.C_SWSP (36,r 5))).run u =
      .ok (.Retire_Success ()) (storeInt c u 144 32) := by
    change (execute_STORE 144 (r 5) (r 2) 4).run u = _
    refine executeStore _ _ _ (by decide) (by decide) src ?_
    have grant := e.lenWrite u fu.stable
    have aligned : (lenPtr .linuxRV p).toNat % 4 = 0 := by
      have h := alignedOffset _ 144 (stackAlign e.geometry) (by decide)
      change (p.frame .bind .linuxRV + BitVec.ofNat 64 144).toNat % 4 = 0
      omega
    obtain ⟨status,ms,mp⟩ := e.mstatus
    obtain ⟨mode,trans⟩ := e.mode u fu.stable
    have store := virtualWrite4 grant aligned status mode
      ((fu.stable.controls .mstatus (by decide)).trans ms) mp
      ((fu.stable.controls .cur_privilege (by decide)).trans e.privilege) trans 32
    exact registerWrite (off := 144) _ (read2 _ _ sp) grant store
  have obs : observe .bind p t = some ⟨plus p.entry 224,2,[(.write,plus (p.frame .bind .linuxRV) 144,4)]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 224 (by decide)]
    change (do let x ← t.regs.get? .x2
               pure (⟨plus p.entry 224,2,[(.write,x+144,4)]⟩ : Event)) = _
    rw [f.sp]
    rfl
  have npc : (storeInt c u 144 32).regs.get? .nextPC = some (plus p.entry 226) := read_put t .nextPC _
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded224 e f) effect npc) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (read_put_other _ .PC .x2 _ (by decide)).trans sp


end Quic.ShellUDP.Bind.RISCV64.BindProof
