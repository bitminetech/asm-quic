import Proofs.QuicOnEERISCV64CertifyReader

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {r : ReaderPlan .linuxRV} {lo : Address} {xs : Wire}

def launchLog (b : Buffers) : List Event :=
  [⟨address b.entry 330,fetchWidth (address b.entry 330) 330,[]⟩,
   ⟨address b.entry 332,fetchWidth (address b.entry 332) 332,[]⟩,
   ⟨address b.entry 334,fetchWidth (address b.entry 334) 334,[]⟩]

theorem launchScope (e : Loaded l a) : Scoped .linuxRV a.b (launchLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 330)
    (by change 330 + _ ≤ 388;have := (fw 330).2;omega) (fw 330).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 332)
    (by change 332 + _ ≤ 388;have := (fw 332).2;omega) (fw 332).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 334)
    (by change 334 + _ ≤ 388;have := (fw 334).2;omega) (fw 334).1 noAccess) ?_
  exact .empty

theorem launch (e : Loaded l a) (z : ReaderImage a r)
    (h : ScanAt l a s 330 ⟨true,some xs⟩ lo) :
    ∃ t, Route engine .linuxRV a.b (children a r)
      ((launchLog a.b).map Observation.step) s t ∧ Calling a r t lo xs := by
  have f := h.exit
  have target := readerTarget e.located e.link e.incoming.1
  obtain ⟨arg,limit⟩ := h.params xs rfl
  obtain ⟨tail,span⟩ := h.deferred xs rfl
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 0) (rhs := 24) (dst := 10) (by decide +kernel)
    (inst330 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arg rfl
  rw [show (0 : Address) + lo = lo by simp] at r0 p1
  let u := regStep l.actualEntry 330 s 10 lo
  change At (a := a) l u 332 at p1
  have hi : HasWord u 18 (endOf lo xs) := limit.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 18) (dst := 11) (by decide +kernel)
    (inst332 u (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl hi rfl
  rw [show (0 : Address) + endOf lo xs = endOf lo xs by simp] at r1 p2
  let w := regStep l.actualEntry 332 u 11 (endOf lo xs)
  change At (a := a) l w 334 at p2
  have align : (a.b.child .params).toNat % 4 = 0 := by
    rw [readerBase e.located,(a.calls _).entryIdentity,(e.link _).1,(e.link _).2.2,l.elfFixed (by simp)]
    decide +kernel
  have dest : (buffers a).entry + BitVec.ofNat 64 334 + sign_extend (m := 64) (-3790#21) =
      a.b.child .params := by rw [target,BitVec.add_assoc];rfl
  obtain ⟨r2,pc,fr,ret⟩ := one_call e p2 (by decide +kernel) rfl
    (inst334 w (e.controls _ p2.frame).2.2) (-3790) rfl _ dest align
  let t := callStep l.actualEntry 334 (a.b.child .params) w
  have path : Path engine .linuxRV a.b (launchLog a.b) s t := by
    unfold launchLog
    rw [e.located.entry]
    exact r0.path.append (r1.path.append r2.path)
  have same : bytes a t = bytes a s := bytes_mem_congr rfl
  have a0 : HasWord t 10 lo := by
    apply HasWord.callKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  have a1 : HasWord t 11 (endOf lo xs) := by
    apply HasWord.callKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  have conn : HasWord t 9 a.b.connection := by
    apply HasWord.callKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact h.conn.regKeep (by decide)
  have sp : HasWord t 2 (a.b.fp .linuxRV) := by
    apply HasWord.callKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact f.sp.regKeep (by decide)
  have keep : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a t) := by rw [same];exact h.outside
  have slice : Span a.b (bytes a t) lo (xs ++ tail) := by rw [same];exact span
  refine ⟨t,.block path (launchScope e),fr,keep,by rw [same];exact f.bank,?_,
    certifyReader e z fr keep slice pc sp ret a0 a1 conn,slice.readerWire r⟩
  change t.regs.get? .x10 = some lo at a0
  change t.regs.get? .x11 = some (endOf lo xs) at a1
  simp only [liveReader,reg,a0,a1,Option.getD_some]

end Quic.OnEE.RISCV64
