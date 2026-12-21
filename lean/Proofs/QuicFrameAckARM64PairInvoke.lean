import Proofs.QuicFrameAckARM64PairEntry

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.Vget (relativeAddress Apart AlignedExtent)
open Quic.TPRead (Stores)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.FrameAck.Registered.PairCall (stack output key site loan)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State} {wire : Wire}

def pairLoad (os : OS) : Load os.profile → Load (pairOS os).profile := by
  cases os <;> exact id

def pairPublic (a : Invocation os) (s : Arm64.State) :=
  V2.Registered.publicKey (a.calls (site os.profile)) s.sp (V2.ARM64.entryWire s) (V2.ARM64.entryCount s)
    (V2.ARM64.entryOut s) (V2.ARM64.wireExtent s) s.mem.read8

theorem pairInvoke (e : Loaded l a) (d : PairGrant l a) (z : SingleGrant a)
    (h : PairReady a s wire) :
    ∃ b : V2.ARM64.Call (pairOS os), b.s = s ∧ b.l = pairLoad os (a.calls (site os.profile)) ∧
      b.key = key os.profile a.b wire ∧ b.bytes = window .extra wire := by
  have eq : ∀ v, untouched os.profile a.b v → s.mem.read8 v = a.initial.mem.read8 v :=
    fun v hv => Quic.StreamAdvance.ARM64.MemoryFrame.outside h.frame v hv.notWritable
  have publicEq : pairPublic a s = key os.profile a.b wire := by
    rw [pairPublic,h.size,h.sp,h.input,h.capacity,h.dest]
    exact PairCall.identify e.incoming.1 e.located e.link h.data
  have data : Vget.wireBytes (V2.ARM64.wireExtent s) s.mem.read8 (V2.ARM64.entryWire s) = window .extra wire := by
    rw [h.size,h.input]
    exact PairCall.input h.data
  have layout : PairCall.Layout os.profile a.b (pairPublic a s) :=
    publicEq.symm ▸ PairCall.layout os.profile a.b wire
  have owned := layout.owned e.geometry (fun v => a.initial.mem.canExec v 1 = true)
  have linked := d.images.loaded e.geometry e.located e.link eq
  rw [← layout.frameEq] at linked
  have ptr : (V2.ARM64.entryOut s) = arg os.profile a.b 24 := h.dest
  unfold output at linked
  rw [← ptr] at linked
  have base : a.b.child .pair = (a.calls (site os.profile)).actualEntry := Call.extra.target e.located
  have lr := h.returning.trans ((pairReturn a).trans (PairCall.resume e.incoming.1 e.located e.link).symm)
  have entry := pairEntry e d z h
  have away := pairAway e
  rw [pairReturn a,← PairCall.resume e.incoming.1 e.located e.link] at away
  have align : (a.b.child .pair + 144).toNat % 4 = 0 := (d.instructions ⟨36,by decide⟩).1
  have frame := pairBody e d h
  have out : Apart (a.b.child .pair) (4 * V2.ARM64.words.length) (V2.ARM64.entryOut s) 24 := by
    rw [h.dest]
    exact regionApart d.images.pair.valid (PairCall.outputValid e.geometry) (d.images.pair.outSep e.geometry)
  rw [base] at entry away align frame out
  have localWord (off : Address) (mem : off ∈ [104,112,120,128]) :
      inside (a.b.scratch os.profile) (V2.ARM64.frameBase s + off) 8 := by
    apply h.framePart e _ (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> decide
  have copy (i : Nat) (hi : i < 8) :
      inside (a.b.scratch os.profile) (relativeAddress (V2.ARM64.frameBase s + 96) i) 1 := by
    rw [relativeAddress,BitVec.add_assoc,show (96 : Address) = BitVec.ofNat 64 96 by rfl,← BitVec.ofNat_add]
    exact h.framePart e (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega) (by decide)
  have write (off : Address) (mem : off ∈ [0,8,16]) :
      s.mem.canWrite (V2.ARM64.entryOut s + off) 8 = true := by
    rw [h.dest,arg,relativeAddress,BitVec.add_assoc]
    apply h.write e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact (e.geometry.slot_part (i := 24) (by decide) (by decide)).1
    · exact (e.geometry.slot_part (i := 32) (by decide) (by decide)).1
    · exact (e.geometry.slot_part (i := 40) (by decide) (by decide)).1
  have fs : V2.Registered.frameSize os.profile = 144 := by cases os <;> rfl
  have extent96 : AlignedExtent (V2.ARM64.frameBase s + 96) 8 := by
    rw [h.fp]
    exact PairCall.frameExtent (i := 96) (n := 8) e.geometry (by rw [fs];decide) (by decide) (by decide)
  have extent104 : AlignedExtent (V2.ARM64.frameBase s + 104) 8 := by
    rw [h.fp]
    exact PairCall.frameExtent (i := 104) (n := 8) e.geometry (by rw [fs];decide) (by decide) (by decide)
  cases os <;> exact ⟨⟨_,s,_,owned,linked,entry,lr,away,align,frame,out,
    fun i hi => h.wireRead e i (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)),
    fun off mem => h.read e (localWord off mem),fun off mem => h.write e (localWord off mem),
    fun i hi => h.read e (copy i hi),fun i hi => h.write e (copy i hi),write,extent96,extent104⟩,
    rfl,rfl,publicEq,data⟩

end Quic.FrameAck.ARM64
