import Proofs.QuicStateSizeRVSave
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
set_option maxHeartbeats 1000000




open Quic.ShellAddress.RISCV64 (return_to_link)
variable {c : Context} {n : Load .linuxRV} {k : Nat} {s : RAMMachine}

def restoreEvent (c : Context) (i : Nat) : TraceEvent :=
  (atSite c.base (64 + 2 * i),some (stackBase c + BitVec.ofNat 64 (8 * i),8),none)

theorem restoreTrace (e : Entry c n) (f : Ready c n s 13 (64 + 2 * k) true) (bound : k < 13)
    (site : 64 + 2 * k ∈ offsets) (rd : regidx) (imm : BitVec 12) (inst : instruction)
    (dec : DecodedAt c s (64 + 2 * k) 2 inst)
    (exec : executeSite inst = execute_LOAD imm (r 2) rd false 8)
    (offset : sign_extend (m := 64) imm = BitVec.ofNat 64 (8 * k))
    (reg : Register) {value : RegisterType reg} (ini : c.entry.regs.get? reg = some value)
    (write : ∀ u, (wX_bits rd (spill c k)).run u = .ok () (put u reg value))
    (nn : .nextPC ≠ reg) (ns : .x2 ≠ reg) (nx : .x10 ≠ reg) (np : .PC ≠ reg) :
    ∃ t, Fetched c.base s [restoreEvent c k] t ∧ Ready c n t 13 (64 + 2 * k + 2) true ∧
      t.regs.get? .x10 = s.regs.get? .x10 ∧
    (∀ q, q ≠ .PC → q ≠ .nextPC → q ≠ reg → t.regs.get? q = s.regs.get? q) ∧
    t.regs.get? reg = c.entry.regs.get? reg := by
  let off := 64 + 2 * k
  let u := stage c s off 2
  let v := put u reg value
  have fu := f.toStateOK.nextPC off 2
  have fv : StateOK c n v 13 true := fu.regs (fu.stable.restore reg ini) rfl
  have hsp : u.regs.get? .x2 = some (stackBase c) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have seen := e.restore u fu.stable (8 * k) (by omega) (by omega) _ (fu.saved k bound)
  have effect : (executeSite inst).run u = .ok (.Retire_Success ()) v := by
    rw [exec]
    refine executeLoad _ _ _ _ _ _ ?_ (write u)
    rw [offset]
    exact grantRead e fu.stable _ (read2 _ _ hsp) seen (alignedOffset _ _ e.alignedStack (by omega))
  have npc : v.regs.get? .nextPC = some (atSite c.base (off+2)) :=
    (read_put_other _ _ _ _ nn).trans (read_put _ _ _)
  have event : observeAt c.base s = some (restoreEvent c k) := by
    simp only [observeAt,f.pc,Bind.bind,Option.bind,offsetAt c.base (64 + 2 * k) (by omega)]
    rw [if_neg (by omega),if_pos (by omega),f.sp,show 4*(64 + 2 * k-64) = 8 * k by omega]
    rfl
  refine ⟨_,.next event (retireAt e f.stable f.pc site dec effect npc) (.done _),
    ⟨fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩,?_,?_,?_⟩
  · exact (read_put_other v .PC .x2 _ (by decide)).trans ((read_put_other _ _ _ _ ns).trans hsp)
  · exact (read_put_other v .PC .x10 _ (by decide)).trans ((read_put_other _ _ _ _ nx).trans
      (read_put_other s .nextPC .x10 _ (by decide)))

  · intro q a b d
    exact (read_put_other v .PC q _ a).trans ((read_put_other u reg q _ d).trans
      (read_put_other s .nextPC q _ b))
  · exact (read_put_other v .PC reg _ (Ne.symm np)).trans ((read_put _ _ _).trans ini.symm)

theorem release (e : Entry c n) (f : Ready c n s 13 90 true)
    (ra : s.regs.get? .x1 = c.entry.regs.get? .x1)
    (r9 : s.regs.get? .x9 = c.entry.regs.get? .x9) :
    ∃ t, Fetched c.base s [(atSite c.base 90,none,none),(atSite c.base 92,none,none)] t ∧
      StateOK c n t 13 true ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧ NormalReturn c t := by
  let u := stage c s 90 2
  let v := put u .x2 c.stack
  have fu := f.toStateOK.nextPC 90 2
  have fv : StateOK c n v 13 true := fu.putReg .x2 _ (by decide)
  have sp : u.regs.get? .x2 = some (stackBase c) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have effect : (executeSite (.C_ADDI16SP 10)).run u = .ok (.Retire_Success ()) v := by
    change (execute_ITYPE 160 (r 2) (r 2) .ADDI).run u = _
    refine add_immediate _ _ _ _ (read2 _ _ sp) ?_
    change (wX_bits (r 2) (c.stack - 160 + 160)).run u = _
    rw [BitVec.sub_add_cancel]
    exact write2 _ _
  have dec : DecodedAt c s 90 2 (.C_ADDI16SP 10) :=
    .compressed _ (by decide) (decode90 _ (zca e f.stable))
  have obs : observeAt c.base s = some (atSite c.base 90,none,none) := by
    simp only [observeAt,f.pc,Bind.bind,Option.bind,offsetAt _ 90 (by decide)]
    rfl
  have npc : v.regs.get? .nextPC = some (atSite c.base 92) :=
    (read_put_other _ .x2 .nextPC _ (by decide)).trans (read_put _ _ _)
  let a := put v .PC (atSite c.base 92)
  let b := stage c a 92 2
  let d := put b .nextPC c.target
  have fa : StateOK c n a 13 true := fv.putReg .PC _ (by decide)
  have fb := fa.nextPC 92 2
  have fd : StateOK c n d 13 true := fb.putReg .nextPC _ (by decide)
  have pc : a.regs.get? .PC = some (atSite c.base 92) := read_put _ _ _
  have jump : (executeSite (.C_JR (r 1))).run b = .ok (.Retire_Success ()) d :=
    return_to_link b c.target (atSite c.base 94) (by simp (disch := decide) only [b,a,v,u,stage,read_put_other,ra,e.ra])
      (read_put _ _ _) e.returnAligned (zca e fb.stable) (noLanding e fb.stable)
  have jd : DecodedAt c a 92 2 (.C_JR (r 1)) :=
    .compressed _ (by decide) (decode92 _ (zca e fa.stable))
  have obs' : observeAt c.base a = some (atSite c.base 92,none,none) := by
    simp only [observeAt,pc,Bind.bind,Option.bind,offsetAt _ 92 (by decide)]
    rfl
  have final := fd.putReg .PC c.target (by decide)
  refine ⟨_,.next obs (retireAt e f.stable f.pc (by decide) dec effect npc)
    (.next obs' (retireAt e fa.stable pc (by decide) jd jump (read_put _ _ _)) (.done _)),
    final,?_,read_put _ _ _,?_,final.stable,?_,?_⟩
  · simp (disch := decide) only [d,b,a,v,u,stage,read_put_other]
  · simp (disch := decide) only [d,b,a,v,stage,read_put_other,read_put]

  · simp (disch := decide) only [d,b,a,v,u,stage,read_put_other,ra]
  · simp (disch := decide) only [d,b,a,v,u,stage,read_put_other,r9]

def postTrace (c : Context) : List TraceEvent :=
  [restoreEvent c 0, restoreEvent c 1, restoreEvent c 2, restoreEvent c 3,
   restoreEvent c 4, restoreEvent c 5, restoreEvent c 6, restoreEvent c 7,
   restoreEvent c 8, restoreEvent c 9, restoreEvent c 10, restoreEvent c 11,
   restoreEvent c 12, (atSite c.base 90,none,none), (atSite c.base 92,none,none)]

theorem epilogue (e : Entry c n) (f0 : Ready c n s 13 64 true) :
    ∃ t, Fetched c.base s (postTrace c) t ∧ StateOK c n t 13 true ∧
      t.regs.get? .x10 = s.regs.get? .x10 ∧ NormalReturn c t := by
  obtain ⟨s1,t64,f1,x1,k1,p1⟩ := restoreTrace (k := 0) e f0 (by decide) (by decide)
    (r 1) 0 (.C_LDSP (0, r 1))
    (.compressed _ (by decide) (decode64 _ (zca e f0.stable))) rfl rfl .x1 (known0 e)
    (fun u => write1 u _) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s2,t66,f2,x2,k2,p2⟩ := restoreTrace (k := 1) e f1 (by decide) (by decide)
    (r 8) 8 (.C_LDSP (1, r 8))
    (.compressed _ (by decide) (decode66 _ (zca e f1.stable))) rfl rfl .x8 (known1 e)
    (fun u => write8 u _) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s3,t68,f3,x3,k3,p3⟩ := restoreTrace (k := 2) e f2 (by decide) (by decide)
    (r 9) 16 (.C_LDSP (2, r 9))
    (.compressed _ (by decide) (decode68 _ (zca e f2.stable))) rfl rfl .x9 (known2 e)
    (fun u => write9 u _) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s4,t70,f4,x4,k4,p4⟩ := restoreTrace (k := 3) e f3 (by decide) (by decide)
    (r 18) 24 (.C_LDSP (3, r 18))
    (.compressed _ (by decide) (decode70 _ (zca e f3.stable))) rfl rfl .x18 (known3 e)
    (fun u => write18 u _) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s5,t72,f5,x5,k5,p5⟩ := restoreTrace (k := 4) e f4 (by decide) (by decide)
    (r 19) 32 (.C_LDSP (4, r 19))
    (.compressed _ (by decide) (decode72 _ (zca e f4.stable))) rfl rfl .x19 (known4 e)
    (fun u => write19 u _) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s6,t74,f6,x6,k6,p6⟩ := restoreTrace (k := 5) e f5 (by decide) (by decide)
    (r 20) 40 (.C_LDSP (5, r 20))
    (.compressed _ (by decide) (decode74 _ (zca e f5.stable))) rfl rfl .x20 (known5 e)
    (fun u => write20 u _) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s7,t76,f7,x7,k7,p7⟩ := restoreTrace (k := 6) e f6 (by decide) (by decide)
    (r 21) 48 (.C_LDSP (6, r 21))
    (.compressed _ (by decide) (decode76 _ (zca e f6.stable))) rfl rfl .x21 (known6 e)
    (fun u => write21 u _) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s8,t78,f8,x8,k8,p8⟩ := restoreTrace (k := 7) e f7 (by decide) (by decide)
    (r 22) 56 (.C_LDSP (7, r 22))
    (.compressed _ (by decide) (decode78 _ (zca e f7.stable))) rfl rfl .x22 (known7 e)
    (fun u => write22 u _) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s9,t80,f9,x9,k9,p9⟩ := restoreTrace (k := 8) e f8 (by decide) (by decide)
    (r 23) 64 (.C_LDSP (8, r 23))
    (.compressed _ (by decide) (decode80 _ (zca e f8.stable))) rfl rfl .x23 (known8 e)
    (fun u => write23 u _) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s10,t82,f10,x10,k10,p10⟩ := restoreTrace (k := 9) e f9 (by decide) (by decide)
    (r 24) 72 (.C_LDSP (9, r 24))
    (.compressed _ (by decide) (decode82 _ (zca e f9.stable))) rfl rfl .x24 (known9 e)
    (fun u => write24 u _) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s11,t84,f11,x11,k11,p11⟩ := restoreTrace (k := 10) e f10 (by decide) (by decide)
    (r 25) 80 (.C_LDSP (10, r 25))
    (.compressed _ (by decide) (decode84 _ (zca e f10.stable))) rfl rfl .x25 (known10 e)
    (fun u => write25 u _) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s12,t86,f12,x12,k12,p12⟩ := restoreTrace (k := 11) e f11 (by decide) (by decide)
    (r 26) 88 (.C_LDSP (11, r 26))
    (.compressed _ (by decide) (decode86 _ (zca e f11.stable))) rfl rfl .x26 (known11 e)
    (fun u => write26 u _) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s13,t88,f13,x13,k13,p13⟩ := restoreTrace (k := 12) e f12 (by decide) (by decide)
    (r 27) 96 (.C_LDSP (12, r 27))
    (.compressed _ (by decide) (decode88 _ (zca e f12.stable))) rfl rfl .x27 (known12 e)
    (fun u => write27 u _) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t,last,ok,hx,normal⟩ := release e f13
    ((k13 .x1 (by decide) (by decide) (by decide)).trans ((k12 .x1 (by decide) (by decide) (by decide)).trans ((k11 .x1 (by decide) (by decide) (by decide)).trans ((k10 .x1 (by decide) (by decide) (by decide)).trans ((k9 .x1 (by decide) (by decide) (by decide)).trans ((k8 .x1 (by decide) (by decide) (by decide)).trans ((k7 .x1 (by decide) (by decide) (by decide)).trans ((k6 .x1 (by decide) (by decide) (by decide)).trans ((k5 .x1 (by decide) (by decide) (by decide)).trans ((k4 .x1 (by decide) (by decide) (by decide)).trans ((k3 .x1 (by decide) (by decide) (by decide)).trans ((k2 .x1 (by decide) (by decide) (by decide)).trans (p1)))))))))))))
    ((k13 .x9 (by decide) (by decide) (by decide)).trans ((k12 .x9 (by decide) (by decide) (by decide)).trans ((k11 .x9 (by decide) (by decide) (by decide)).trans ((k10 .x9 (by decide) (by decide) (by decide)).trans ((k9 .x9 (by decide) (by decide) (by decide)).trans ((k8 .x9 (by decide) (by decide) (by decide)).trans ((k7 .x9 (by decide) (by decide) (by decide)).trans ((k6 .x9 (by decide) (by decide) (by decide)).trans ((k5 .x9 (by decide) (by decide) (by decide)).trans ((k4 .x9 (by decide) (by decide) (by decide)).trans (p3)))))))))))
  exact ⟨t,t64.append (t66.append (t68.append (t70.append (t72.append (t74.append (t76.append (t78.append (t80.append (t82.append (t84.append (t86.append (t88.append (last))))))))))))),ok,
    hx.trans (x13.trans (x12.trans (x11.trans (x10.trans (x9.trans (x8.trans (x7.trans (x6.trans (x5.trans (x4.trans (x3.trans (x2.trans (x1))))))))))))),normal⟩

end Quic.StateSize.RISCV64
