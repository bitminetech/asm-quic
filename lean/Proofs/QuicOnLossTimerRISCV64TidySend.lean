import Proofs.QuicOnLossTimerRISCV64DetectWalk
import Proofs.QuicOnLossTimerTrimFacts
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat}

structure TidyStart (a : Invocation) (r : Ring) (n : Nat) (m : Bytes) (s : RAMMachine) : Prop where
  framed : Framed a s
  pc : s.regs.get? .PC = some (a.b.child .tidy)
  link : s.regs.get? .x1 = some (a.b.resume .linuxRV 2)
  sp : s.regs.get? .x2 = some (a.b.fp .linuxRV)
  metadata : s.regs.get? .x10 = some (a.b.connection + 2200)
  records : s.regs.get? .x11 = some (recordBase a.b r)
  view : View a.b (bytes a s) m
  shape : RingShape a.b r n (nodeData a.b m)

def tidySendLog (p : Buffers) : List Event :=
  [⟨p.entry + 92, 4, []⟩,
   ⟨p.entry + 96, 4, [(.read, p.connection + 2192,8)]⟩,
   ⟨p.entry + 100, 4, []⟩,
   ⟨p.entry + 104, 4, []⟩,
   ⟨p.entry + 106, 4, []⟩]

theorem tidySendScope (e : Loaded load a) :
    Scoped .linuxRV a.b (tidySendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, a.b.connection + 2192,8) from .inr (.inl (g.connWord (off := 2192) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 100) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 106) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem tidySend (e : Loaded load a)
    (c : Detected a s r n) :
    ∃ t, Runs a (tidySendLog a.b) s t ∧ TidyStart a r n (bytes a s) t ∧ DetectSaved a t := by
  have g := e.geometry
  have area := g.connWord (off := 2192) (by decide)
  have fit : (a.b.connection + 2192).toNat + 8 ≤ 2^64 := subvalid g.state area
  have val := (c.shape.words g).1
  have p := c.here
  rw [e.caller] at p
  have align : (a.b.connection + 2192).toNat % 8 = 0 := by
    have pos := g.at_conn (d := 2192) (by decide)
    change (a.b.connection + 2192).toNat = _ at pos
    rw [pos,Nat.add_mod,g.connExtent.1]
  obtain ⟨r39,p40⟩ := one_addi e p (by decide) (src := 9) (dst := 31) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c.conn 2047 rfl
  let u40 := regStep load.actualEntry 92 s 31 (a.b.connection + 2047)
  change At (a := a) load u40 96 at p40
  have x40 : HasWord u40 31 (a.b.connection + 2047) := word_set (n := 31) (validReg _ (by decide)) _
  have value : mappedBytes (mapping a u40) (a.b.connection + 2192) 8 = BitVec.ofNat 64 r.base :=
    (mappedWord (m := bytes a s) fit rfl).trans val
  obtain ⟨r40,p41⟩ := one_load8 e p40 (by decide) (src := 31) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x40 145 rfl
    (a.b.connection + 2192) (by rw [BitVec.add_assoc];rfl) ⟨by decide,align,.inr (.inl area)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at r40 p41
  have see : reg u40 .x31 = a.b.connection + 2047 := by
    have h : u40.regs.get? .x31 = some (a.b.connection + 2047) := x40
    simp [reg,h]
  let u41 := regStep load.actualEntry 96 u40 11 (BitVec.ofNat 64 r.base)
  change At (a := a) load u41 100 at p41
  have x41 : HasWord u41 31 (a.b.connection + 2047) := x40.regKeep (by decide)
  obtain ⟨r41,p42⟩ := one_addi e p41 (by decide) (src := 31) (dst := 10) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ x41 153 rfl
  rw [show a.b.connection + 2047 + sign_extend (m := 64) (153 : BitVec 12) = a.b.connection + 2200 by rw [BitVec.add_assoc];rfl] at r41 p42
  let u42 := regStep load.actualEntry 100 u41 10 (a.b.connection + 2200)
  change At (a := a) load u42 104 at p42
  have lhs : HasWord u42 11 (BitVec.ofNat 64 r.base) := (word_set (n := 11) (validReg _ (by decide)) _).regKeep (by decide)
  have rhs : HasWord u42 22 a.b.state := ((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r42,p43⟩ := one_add e p42 (by decide) (lhs := 11) (rhs := 22) (dst := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs rhs rfl
  rw [BitVec.add_comm (BitVec.ofNat 64 r.base)] at r42 p43
  let u43 := regStep load.actualEntry 104 u42 11 (recordBase a.b r)
  change At (a := a) load u43 106 at p43
  have aligned : (a.b.child .tidy).toNat % 4 = 0 := by
    have eq : (callSite .linuxRV 2).kind = .tidy := rfl
    rw [← eq,e.located.child,(a.calls 2).entryIdentity,(e.link 2).1,
      (a.calls 2).elfFixed (.inr (.inr rfl))]
    rfl
  let t := callStep load.actualEntry 106 (a.b.child .tidy) u43
  obtain ⟨r43,dest,frame,link⟩ := one_call e p43 (by decide) rfl (-2970) rfl _ (target2 e) aligned
  have run := r39.append (r40.append (r41.append (r42.append (r43))))
  simp only [observe,e.width,see,BitVec.add_assoc,List.cons_append,List.nil_append] at run
  refine ⟨t,?_,⟨c.framed.mem frame rfl,dest,link,?_,?_,?_,fun _ _ => rfl,c.shape⟩,⟨c.bank,?_,?_⟩⟩
  · unfold tidySendLog
    rw [e.entry];exact run
  · exact ((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).callKeep (by decide)
  · exact (word_set (n := 11) (validReg _ (by decide)) _).callKeep (by decide)
  · exact (rhs.regKeep (by decide)).callKeep (by decide)
  · exact ((((c.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)

end Quic.OnLossTimer.RISCV64
