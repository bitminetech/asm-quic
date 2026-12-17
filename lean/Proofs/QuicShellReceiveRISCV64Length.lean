import Proofs.QuicShellReceiveRISCV64Result
import Proofs.QuicShellReceiveRegions
import Proofs.QuicShellSockaddrRISCV64RAM

noncomputable section
namespace Quic.ShellUDP.Receive.RISCV64.ReceiveProof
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

variable {env : ShellReceive.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellReceive (Input Datagram)
open Quic.ShellSockaddr.RISCV64 (read)
variable {w : Input} {past : Prefix} {off i : Nat} {fd : Word}
set_option linter.unusedSimpArgs false

open Quic.ShellSockaddr.RISCV64 (patch executeStore registerWrite virtualWrite4)

def storeLen (c : Layout) (u : RAMMachine) := patch u (plus c.stack 144) (n := 4) 32

theorem lenByte (e : Loaded c l p s) {j : Nat} (lt : j < 4) :
    c.frame.Contains (plus (plus c.stack 144) j) :=
  offset_in e.stackValid (inside_offset e.stackValid (d := 144) (w := 4)
    (by change 144+4 ≤ 160;decide) (by decide)) lt

theorem lenOutside (u : RAMMachine) (c : Layout) (i : Nat)
    (out : ∀ j < 4, i ≠ (plus (plus c.stack 144) j).toNat) :
    (storeLen c u).mem[i]? = u.mem[i]? := by
  unfold storeLen patch
  simp only [show List.range 4 = [0,1,2,3] from rfl,List.foldl_cons,List.foldl_nil]
  erw [patchRAM_outside _ _ _ _ (out 3 (by decide)),patchRAM_outside _ _ _ _ (out 2 (by decide)),
    patchRAM_outside _ _ _ _ (out 1 (by decide)),patchRAM_outside _ _ _ _ (out 0 (by decide))]

theorem lenSaved (e : Loaded c l p s) (f : Saved c p s t 13) :
    Saved c p s (storeLen c t) 13 := by
  refine ⟨⟨f.stable.controls,?_,f.stable.resident.trans
    (RetainsRAM.patchList t (plus c.stack 144) (List.range 4)
      (fun i => (32#32).extractLsb' (8 * i) 8))⟩,?_,?_⟩
  · intro i hit
    rw [lenOutside _ _ _ (fun j hj eq => e.stackSafe _ (lenByte e hj) (eq ▸ hit))]
    exact f.stable.protectedBytes i hit
  · intro j hj i hi
    rw [lenOutside _ _ _ ?_]
    · exact f.saved j hj i hi
    intro k hk eq
    have same := BitVec.eq_of_toNat_eq eq
    unfold phys plus at same
    rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at same
    have diff := congrArg (fun v : Word => (v-c.stack).toNat) same
    simp only [BitVec.add_comm c.stack,
      BitVec.add_sub_cancel,BitVec.toNat_ofNat] at diff
    omega
  · intro x away
    rw [lenOutside t c x.toNat (fun j hj eq => away (.inl (by rw [BitVec.eq_of_toNat_eq eq];exact lenByte e hj)))]
    exact f.frame x away

theorem step90 (e : Loaded c l p s) (f : At c p s t 13 90)
    (known : t.regs.get? .x5 = some 32) :
    let v := put (storeLen c (stage p t 90 2)) .PC (plus p.entry 92)
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 90 2 (.frame .write 144 4)] v ∧
      At c p s v 13 92 := by
  let u := stage p t 90 2
  have fu := f.toSaved.nextPC 90 2
  have fv := lenSaved e fu
  have sp : u.regs.get? .x2 = some (p.frame .receive .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have src := read5 u 32 ((read_put_other _ .nextPC .x5 _ (by decide)).trans known)
  have effect : (executeSite (.C_SWSP (36,r 5))).run u =
      .ok (.Retire_Success ()) (storeLen c u) := by
    change (execute_STORE 144 (r 5) (r 2) 4).run u = _
    refine executeStore _ _ _ (by decide) (by decide) src ?_
    have grant := e.lenWrite u fu.stable
    have aligned : (lenPtr .linuxRV p).toNat % 4 = 0 := by
      rw [lenNat e.geometry]
      have h := stackAlign e.geometry
      change ((p.frame .receive .linuxRV).toNat+144)%4 = 0
      omega
    obtain ⟨status,ms,mp⟩ := e.mstatus
    obtain ⟨mode,trans⟩ := e.mode u fu.stable
    have store := virtualWrite4 grant aligned status mode
      ((fu.stable.controls .mstatus (by decide)).trans ms) mp
      ((fu.stable.controls .cur_privilege (by decide)).trans e.privilege) trans 32
    exact registerWrite (off := 144) _ (read2 _ _ sp) grant store
  have obs : observe .receive p t = some ⟨plus p.entry 90,2,[(.write,plus (p.frame .receive .linuxRV) 144,4)]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 90 (by decide)]
    change (do let x ← t.regs.get? .x2
               pure (⟨plus p.entry 90,2,[(.write,x+144,4)]⟩ : Event)) = _
    rw [f.sp]
    rfl
  have npc : (storeLen c u).regs.get? .nextPC = some (plus p.entry 92) := read_put t .nextPC _
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded90 e f) effect npc) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (read_put_other _ .PC .x2 _ (by decide)).trans sp

theorem lenValue (c : Layout) (s : RAMMachine) :
    ((word (storeLen c s) (plus c.stack 144)).setWidth 32).zeroExtend 64 = 32 := by
  let a := plus c.stack 144
  have sep (j k : Nat) (hj : j < 4) (hk : k < 4) (hne : j ≠ k) :
      (a + BitVec.ofNat 64 j).toNat ≠ (a + BitVec.ofNat 64 k).toNat := by
    intro eq
    have jl : j < 2^64 := by omega
    have kl : k < 2^64 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt jl,
      Nat.mod_eq_of_lt kl] at eq
    have bound := a.isLt
    omega
  have b0 : read (storeLen c s) (a+0#64) = 32 := by
    change ((patch s a (n := 4) 32).mem[(a + BitVec.ofNat 64 0).toNat]?).getD 0 = _
    simp only [patch, show List.range 4 = [0,1,2,3] from rfl,List.foldl_cons,List.foldl_nil]
    erw [patchRAM_outside _ _ _ _ (sep 0 3 (by decide) (by decide) (by decide))]
    erw [patchRAM_outside _ _ _ _ (sep 0 2 (by decide) (by decide) (by decide))]
    erw [patchRAM_outside _ _ _ _ (sep 0 1 (by decide) (by decide) (by decide))]
    erw [patchRAM_at _ (a + BitVec.ofNat 64 0) _]
    rfl
  have b1 : read (storeLen c s) (a+1) = 0 := by
    change ((patch s a (n := 4) 32).mem[(a + BitVec.ofNat 64 1).toNat]?).getD 0 = _
    simp only [patch, show List.range 4 = [0,1,2,3] from rfl,List.foldl_cons,List.foldl_nil]
    erw [patchRAM_outside _ _ _ _ (sep 1 3 (by decide) (by decide) (by decide))]
    erw [patchRAM_outside _ _ _ _ (sep 1 2 (by decide) (by decide) (by decide))]
    erw [patchRAM_at _ (a + BitVec.ofNat 64 1) _]
    rfl
  have b2 : read (storeLen c s) (a+2) = 0 := by
    change ((patch s a (n := 4) 32).mem[(a + BitVec.ofNat 64 2).toNat]?).getD 0 = _
    simp only [patch, show List.range 4 = [0,1,2,3] from rfl,List.foldl_cons,List.foldl_nil]
    erw [patchRAM_outside _ _ _ _ (sep 2 3 (by decide) (by decide) (by decide))]
    erw [patchRAM_at _ (a + BitVec.ofNat 64 2) _]
    rfl
  have b3 : read (storeLen c s) (a+3) = 0 := by
    change ((patch s a (n := 4) 32).mem[(a + BitVec.ofNat 64 3).toNat]?).getD 0 = _
    simp only [patch, show List.range 4 = [0,1,2,3] from rfl,List.foldl_cons,List.foldl_nil]
    erw [patchRAM_at _ (a + BitVec.ofNat 64 3) _]
    rfl
  change ((word (storeLen c s) a).setWidth 32).zeroExtend 64 = _
  unfold word
  rw [BitVec.add_zero] at b0
  rw [b3,b2,b1,b0]
  apply BitVec.eq_of_toNat_eq
  have pack {n : Nat} (hi : BitVec n) (lo : BitVec 8) :
      (hi ++ lo).toNat = hi.toNat*256+lo.toNat := by
    rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt lo.isLt]
    simp [Nat.shiftLeft_eq]
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,pack,show (32 : BitVec 8).toNat = 32 by rfl,
    show (0 : BitVec 8).toNat = 0 by rfl,show (32 : BitVec 64).toNat = 32 by rfl]
  omega

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
