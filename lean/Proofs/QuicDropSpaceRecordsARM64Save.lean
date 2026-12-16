import Proofs.QuicDropSpaceRecordsARM64Step

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}

theorem Context.pair (h : Context c d i s.mem) (hi : i+2 ≤ 12)
    (lo : BitVec 5) (high : BitVec 5) (p : Word)
    (start : p = stackWord c.a.b i)
    (first : reg s lo = reg c.s (savedReg i))
    (second : reg s high = reg c.s (savedReg (i+1))) :
    Context c d (i+2) (savedPair s p lo high) := by
  have next : p+8 = stackWord c.a.b (i+1) := by
    rw [start]
    simp [stackWord,w,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]
  unfold savedPair
  rw [next,start,first,second]
  exact (h.save (by omega)).save (by omega)

def saves (b : Buffers) :=
  [.fetch (addr b.base 0),.write (fp b) 16,.fetch (addr b.base 1)] ++ saveEvents b.base (fp b) 5

theorem saveAll (c : Call os) : ∃ t, Route c.a.b c.s (saves c.a.b) t ∧ Live c c.a.data t ∧
    t.pc = addr c.a.b.base 7 ∧ reg t 0 = c.a.b.state ∧ reg t 1 = c.a.b.request := by
  let b := c.a.b
  let a := allocateState b.base c.s
  let s := framePointerState b.base a
  have loc : frame c.s = fp b := by rw [frame,c.sp];rfl
  have entry : c.s.pc = addr b.base 0 := by simpa [b,addr] using c.entry
  have al := Quic.DerSigGet.ARM64.spAlignedOf c.s (by rw [c.sp];exact c.aligned)
  have run := allocateFetched b.base c.s entry c.running al c.perms.image
    (c.perms.stackWrite _ (by rw [loc];simpa [b,stackWord,w] using c.ws (j := 0) (by decide)))
    (c.perms.stackWrite _ (by rw [loc];exact c.ws (j := 1) (by decide)))
  have init : Context c c.a.data 2 a.mem :=
    (Context.init c).pair (s := c.s) (by decide) 29 30 (frame c.s) (by simpa [stackWord,w,b] using loc) rfl rfl
  have step := framePointerFetched b.base a rfl c.running init.permits.image
  have push : Context c c.a.data 2 s.mem := init
  have sp : s.sp = fp b := loc
  have aligned := Quic.DerSigGet.ARM64.spAlignedOf s (by rw [sp];exact c.alignedFP)
  have separate (n : Nat) (hn : n < 5) :
      Apart b.base (4 * body.length) (s.sp + pairOffset n) 16 := by
    have e := c.protectedText (caller c.a.b) (by simp)
    have fit : Fits (stack c.a.b) (s.sp + pairOffset n) 16 := by
      rw [sp]
      exact fits c.fs (i := 16+16*n) (by change _ ≤ 112;omega) (by decide)
    exact Registered.separate e.1 c.fs e.2.2.1
      (x := (caller c.a.b).base) (n := 252) ⟨Nat.le_refl _,Nat.le_refl _⟩ fit
  have lo (n : Nat) (hn : n < 5) : s.mem.canWrite (s.sp + pairOffset n) 8 = true := by
    rw [sp]
    exact push.permits.stackWrite _ (c.stackFits (j := 16+16*n) (by omega))
  have hi (n : Nat) (hn : n < 5) : s.mem.canWrite (s.sp + pairOffset n + 8) 8 = true := by
    rw [sp,pairOffset,BitVec.add_assoc]
    have eq : BitVec.ofNat 64 (16+16*n) + 8 = w (16+16*n+8) := by simp [w,BitVec.ofNat_add]
    rw [eq]
    exact push.permits.stackWrite _ (c.stackFits (by omega))
  obtain ⟨pushed,pc,_,_,_,_,_,_⟩ := savePairsFetched b.base s rfl c.running aligned
    push.permits.image separate lo hi 5 (by decide)
  have h1 : Context c c.a.data 4 (saveState b.base s 1).mem :=
    push.pair (s := saveState b.base s 0) (by decide) (pairFirst 0) (pairSecond 0)
      ((saveState b.base s 0).sp + pairOffset 0) (congrArg (· + pairOffset 0) sp) rfl rfl
  have h2 : Context c c.a.data 6 (saveState b.base s 2).mem :=
    h1.pair (s := saveState b.base s 1) (by decide) (pairFirst 1) (pairSecond 1)
      ((saveState b.base s 1).sp + pairOffset 1) (congrArg (· + pairOffset 1) sp) rfl rfl
  have h3 : Context c c.a.data 8 (saveState b.base s 3).mem :=
    h2.pair (s := saveState b.base s 2) (by decide) (pairFirst 2) (pairSecond 2)
      ((saveState b.base s 2).sp + pairOffset 2) (congrArg (· + pairOffset 2) sp) rfl rfl
  have h4 : Context c c.a.data 10 (saveState b.base s 4).mem :=
    h3.pair (s := saveState b.base s 3) (by decide) (pairFirst 3) (pairSecond 3)
      ((saveState b.base s 3).sp + pairOffset 3) (congrArg (· + pairOffset 3) sp) rfl rfl
  have h5 : Context c c.a.data 12 (saveState b.base s 5).mem :=
    h4.pair (s := saveState b.base s 4) (by decide) (pairFirst 4) (pairSecond 4)
      ((saveState b.base s 4).sp + pairOffset 4) (congrArg (· + pairOffset 4) sp) rfl rfl
  rw [loc] at run
  rw [sp] at pushed
  refine ⟨_,.scalar (run.append (step.append pushed)) ?_,⟨h5,sp,c.running,rfl,⟨rfl,rfl⟩⟩,pc,c.state,c.source⟩
  simp (disch := decide) [saves,saveEvents,here,writeHere]

end Quic.DropSpaceRecords.ARM64
