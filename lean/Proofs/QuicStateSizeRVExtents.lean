import Proofs.QuicStateSizeRVPrepare
import Proofs.QuicStateSizeRVDecode
import Proofs.RISCV64WordRAM
import Proofs.QuicShellAddressRISCV64Effects

noncomputable section
namespace Quic.StateSize.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellSockaddr (Address TraceEvent Within Apart)
open Quic.Put24.Contract (Load)
open Quic.ShellInit.RISCV64 (executeSite Holds ReadGrant)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000





variable {c : Context} {n : Load .linuxRV} {s : RAMMachine}


def extStore (c : Context) (s : RAMMachine) (off d : Nat) (w : Address) :=
  put (patchWord (stage c s off 4) (c.physicalStack + BitVec.ofNat 64 d) w) .PC (atSite c.base (off+4))

theorem upperPatch (e : Entry c n) (h : StateOK c n s 13 false)
    (d : Nat) (lo : 112 ≤ d) (hi : d+8 ≤ 160) (w : Address) :
    StateOK c n (patchWord s (c.physicalStack + BitVec.ofNat 64 d) w) 13 false := by
  have inside (p : Address) (hit : Within (c.physicalStack + BitVec.ofNat 64 d) 8 p) :
      Within c.physicalStack 160 p := by
    obtain ⟨i,hi,rfl⟩ := hit
    exact ⟨d + i,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩
  refine ⟨h.stable.patch _ _ (fun p v => e.stackSafe _ (inside _ v)),?_,?_,fun eq => by cases eq⟩
  · intro i hi
    apply disjointPatch (h.saved i hi)
    rintro p ⟨j,hj,rfl⟩ ⟨l,hl,eq⟩
    unfold phys at eq
    rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
    have neq := congrArg (fun p : Address => (p - c.physicalStack).toNat) eq
    simp only [BitVec.add_comm c.physicalStack,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at neq
    omega
  · intro p away ok
    rw [patchWord_outside _ _ _ _ (fun j hj eq => away (inside _ ⟨j,hj,BitVec.eq_of_toNat_eq eq⟩))]
    exact h.frame p away ok

theorem extentStep {off d : Nat} {w : Address} {imm : BitVec 12}
    (e : Entry c n) (f : Ready c n s 13 off false)
    (site : off ∈ offsets)
    (dec : DecodedAt c s off 4 (.STORE (imm,r 5,r 11,8)))
    (lo : 112 ≤ d) (hi : d+8 ≤ 160) (aligned : d%8 = 0)
    (ptr : s.regs.get? .x11 = some (stackBase c+112))
    (val : s.regs.get? .x5 = some w)
    (addr : stackBase c+112+sign_extend (m := 64) imm = stackBase c+BitVec.ofNat 64 d)
    (obs : observeAt c.base s = some (atSite c.base off,none,some (stackBase c+BitVec.ofNat 64 d,8))) :
    Fetched c.base s [(atSite c.base off,none,some (stackBase c+BitVec.ofNat 64 d,8))] (extStore c s off d w) ∧
    Ready c n (extStore c s off d w) 13 (off+4) false ∧
    Holds (extStore c s off d w) (c.physicalStack+BitVec.ofNat 64 d) w := by
  let u := stage c s off 4
  let v := patchWord u (c.physicalStack+BitVec.ofNat 64 d) w
  have fu := f.toStateOK.nextPC off 4
  have fv : StateOK c n v 13 false := upperPatch e fu d lo hi w
  have src : u.regs.get? .x5 = some w :=
    (read_put_other _ .nextPC .x5 _ (by decide)).trans val
  have base : u.regs.get? .x11 = some (stackBase c+112) :=
    (read_put_other _ .nextPC .x11 _ (by decide)).trans ptr
  have effect : (executeSite (.STORE (imm,r 5,r 11,8))).run u = .ok (.Retire_Success ()) v :=
    run_store_word _ _ (e.save u fu.stable d hi aligned) (alignedOffset _ _ e.alignedStack aligned)
      _ (read11 _ _ base) addr (read5 _ _ src)
  have npc : v.regs.get? .nextPC = some (atSite c.base (off+4)) := by
    unfold v; rw [wordRegs]; exact read_put _ _ _
  refine ⟨.next obs (retireAt e f.stable f.pc site dec effect npc) (.done _),
    ⟨fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩,patchWord_byte u _ _⟩
  exact (read_put_other v .PC .x2 _ (by decide)).trans (by
    unfold v; rw [wordRegs]; exact (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp)

def extentTrace (c : Context) : List TraceEvent :=
  [(atSite c.base 40,none,some (stackBase c+112,8)),(atSite c.base 44,none,none),
   (atSite c.base 48,none,some (stackBase c+120,8))]

structure Args (c : Context) (s : RAMMachine) : Prop where
  saved : s.regs.get? .x9 = some c.dest
  config : s.regs.get? .x10 = some c.ctx
  extents : s.regs.get? .x11 = some (stackBase c+112)
  layout : s.regs.get? .x12 = some (stackBase c+128)
  len : Holds s (c.physicalStack+112) 192
  size : Holds s (c.physicalStack+120) 32

theorem extents (e : Entry c n) (f : Ready c n s 13 40 false)
    (dst : s.regs.get? .x9 = some c.dest) (src : s.regs.get? .x10 = some c.ctx)
    (arr : s.regs.get? .x11 = some (stackBase c+112))
    (layout : s.regs.get? .x12 = some (stackBase c+128))
    (value : s.regs.get? .x5 = some 192#64) :
    ∃ t, Fetched c.base s (extentTrace c) t ∧ Ready c n t 13 52 false ∧ Args c t := by
  have d40 : DecodedAt c s 40 4 (.STORE (0,r 5,r 11,8)) := by
    refine .full _ (by decide) ?_
    rw [wordAt _ _ _ (by decide)]; exact decode40 s (noLanding e f.stable)
  have obs40 : observeAt c.base s = some (atSite c.base 40,none,some (stackBase c+112,8)) := by
    simp only [observeAt,f.pc,Bind.bind,Option.bind,offsetAt _ 40 (by decide),arr]
    rfl
  let a := extStore c s 40 112 192
  obtain ⟨r40,fa,h40⟩ := extentStep (d := 112) e f (by decide) d40 (by decide)
    (by decide) (by decide) arr value (by change stackBase c+112+0#64 = _; simp) obs40
  have apc : a.regs.get? .PC = some (atSite c.base 44) := fa.pc
  have d44 : DecodedAt c a 44 4 (.ITYPE (32,r 0,r 5,.ADDI)) := by
    refine .full _ (by decide) ?_
    rw [wordAt _ _ _ (by decide)]; exact decode44 a (noLanding e fa.stable)
  have obs44 : observeAt c.base a = some (atSite c.base 44,none,none) := by
    simp only [observeAt,apc,Bind.bind,Option.bind,offsetAt _ 44 (by decide)]; rfl
  let b := regStep c a 44 4 .x5 32
  have effect : (executeSite (.ITYPE (32,r 0,r 5,.ADDI))).run (stage c a 44 4) =
      .ok (.Retire_Success ()) (put (stage c a 44 4) .x5 32) :=
    add_immediate 32 (r 0) (r 5) 0 rfl (write5 _ _)
  obtain ⟨r44,fb⟩ := regTrace (reg := .x5) (value := 32) e fa (by decide) d44
    (by decide) (by decide) (by decide) effect obs44
  have bpc : b.regs.get? .PC = some (atSite c.base 48) := fb.pc
  have ptr : b.regs.get? .x11 = some (stackBase c+112) := by
    simp (disch := decide) only [b,a,regStep,extStore,stage,wordRegs,read_put_other,arr]
  have v : b.regs.get? .x5 = some 32#64 := by
    simp (disch := decide) only [b,regStep,read_put_other,read_put]; rfl
  have d48 : DecodedAt c b 48 4 (.STORE (8,r 5,r 11,8)) := by
    refine .full _ (by decide) ?_
    rw [wordAt _ _ _ (by decide)]; exact decode48 b (noLanding e fb.stable)
  have obs48 : observeAt c.base b = some (atSite c.base 48,none,some (stackBase c+120,8)) := by
    simp only [observeAt,bpc,Bind.bind,Option.bind,offsetAt _ 48 (by decide),ptr]
    simp [BitVec.add_assoc]
  let t := extStore c b 48 120 32
  obtain ⟨r48,ft,h48⟩ := extentStep (d := 120) e fb (by decide) d48 (by decide)
    (by decide) (by decide) ptr v (by rw [BitVec.add_assoc]; rfl) obs48
  refine ⟨t,r40.append (r44.append r48),ft,⟨?_,?_,?_,?_,?_,h48⟩⟩
  · simp (disch := decide) only [t,b,a,regStep,extStore,stage,wordRegs,read_put_other,dst]
  · simp (disch := decide) only [t,b,a,regStep,extStore,stage,wordRegs,read_put_other,src]
  · simp (disch := decide) only [t,extStore,stage,wordRegs,read_put_other,ptr]
  · simp (disch := decide) only [t,b,a,regStep,extStore,stage,wordRegs,read_put_other,layout]
  · have h : Holds (stage c b 48 4) (c.physicalStack + 112) 192 := h40
    apply disjointPatch (b := c.physicalStack + BitVec.ofNat 64 120) (x := 32) h
    rintro p ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
    bv_omega

end Quic.StateSize.RISCV64
