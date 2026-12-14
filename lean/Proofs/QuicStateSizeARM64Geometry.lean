import Proofs.QuicStateSizeARM64Setup

namespace Quic.StateSize.ARM64

open Arm64 hiding TraceEvent
open Quic.Baseline (Address Region Equal)
open Quic.Put24.Contract (Load Profile Event)
open Quic.Layout.ARM64 (OS configPtr extentPtr outputPtr byteAt)
open Quic.Layout.Registered (Observation)
open Quic.StateSize.Registered
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.CloseTimer.ARM64 (word_roundtrip write64_readOutside write64_canRead)
open Quic.ShellInit.ARM64 (saveBase saved slot saveWords savePre save readPair readLast alignedMask saveAligned atSite)
open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)

variable {os : OS} {l : Load os.profile} {a : Invocation os}
open Quic.Layout.ARM64 (readWord_at)

theorem locations (e : Entry os l a) :
    a.child.actualEntry = l.actualEntry-400 ∧ a.child.actualCall = l.actualEntry+60 := by
  rw [a.child.entryIdentity,a.child.callIdentity,l.entryIdentity,e.dispatch.layout,
    e.dispatch.nested,e.dispatch.slide,e.dispatch.symbol]
  cases os <;> simp only [Quic.Layout.Registered.linkedEntry,OS.profile,childSite,dispatch] <;> bv_omega

theorem siteLengths (e : Entry os l a)
    {site : Quic.Layout.Registered.Incoming}
    (mem : site ∈ Quic.Layout.Registered.incoming os.profile)
    (pos : a.child.linkedCall = Quic.Layout.Registered.linkedEntry os.profile + BitVec.ofNat 64 site.offset) :
    site.setup.length = 40 ∧ (site.setup ++ site.call ++ site.continuation).length = 48 := by
  rw [e.dispatch.nested,e.dispatch.symbol] at pos
  cases os <;> simp only [OS.profile,Quic.Layout.Registered.incoming,List.mem_cons,List.not_mem_nil,
    or_false] at mem <;> rcases mem with rfl | rfl
  all_goals first | exact ⟨rfl,rfl⟩ | exact False.elim ((by decide +kernel : ¬ _) pos)

theorem workNat (e : Entry os l a) : (work a.cpu).toNat = a.cpu.sp.toNat-144 := by
  rw [work,BitVec.toNat_sub_of_le (show (144 : Address).toNat ≤ a.cpu.sp.toNat from e.start.room)]
  rfl

theorem workAligned (e : Entry os l a) : (work a.cpu).toNat % 16 = 0 := by
  rw [workNat e]
  have h := e.start.stack
  have n := e.start.room
  omega

theorem scratchEq (l : Load os.profile) (a : Invocation os) :
    (buffers l a).stack os.profile = scratch a.cpu ∧
    (buffers l a).scratch os.profile = scratch a.cpu := by cases os <;> exact ⟨rfl,rfl⟩

theorem frameApart (e : Entry os l a) {r : Region}
    (mem : r ∈ [(buffers l a).input,(buffers l a).output,
      (buffers l a).code os.profile,(buffers l a).child os.profile]) :
    (scratch a.cpu).Disjoint r := by
  rw [← (scratchEq l a).1]
  exact e.geometry.stackApart _ mem

theorem layoutImage (e : Entry os l a) :
    Quic.Layout.ARM64.HasImage a.child.actualEntry (extents a.cpu) := by
  have f := frame15 e.start
  intro i
  obtain ⟨align,exe,code⟩ := e.layout i
  refine ⟨align,(f.executable _ _).trans exe,?_⟩
  rw [← code,f.read32]
  intro j hj hit
  apply frameApart e (r := (buffers l a).child os.profile) (by simp) _ hit
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have bound : i.val < 98 := i.isLt
  exact inside e.geometry.layoutValid (by cases os <;> change 4*i.val+j < 392 <;> omega)

theorem layoutLink (e : Entry os l a) :
    Quic.Layout.Registered.LinkedCall os.profile a.child (extents a.cpu).read8
      (fun addr n => (extents a.cpu).canExec addr n = true) ⟨work a.cpu + 16,32⟩ := by
  obtain ⟨target,site,mem,pos,valid,exe,sep,img⟩ := e.setup
  have f := frame15 e.start
  refine ⟨target,site,mem,pos,valid,(f.executable _ _).trans exe,sep,?_⟩
  intro i hi
  rw [← img i hi,f.outside]
  intro hit
  obtain ⟨setupLen,len⟩ := siteLengths e mem pos
  rw [(locations e).2,setupLen] at hit
  rw [len] at hi
  have loc : l.actualEntry+60-BitVec.ofNat 64 40 + BitVec.ofNat 64 i =
      l.actualEntry + BitVec.ofNat 64 (20 + i) := by rw [BitVec.ofNat_add]; bv_omega
  rw [loc] at hit
  exact e.start.stackApart _ hit (inside e.start.code (by change 20 + i < 108; omega))

theorem configuration (e : Entry os l a) :
    Quic.Layout.Registered.configOffsets.map
      (Quic.Layout.readWord (byteAt (child l.actualEntry a.cpu) (configPtr a.cpu))) =
    Quic.Layout.Registered.configOffsets.map
      (Quic.Layout.readWord (byteAt a.cpu (configPtr a.cpu))) := by
  apply List.map_congr_left
  intro i hi
  have lim : ∀ i ∈ Quic.Layout.Registered.configOffsets, i + 8 ≤ 192 := by decide +kernel
  rw [readWord_at,readWord_at]
  apply congrArg BitVec.toNat
  apply (frame15 e.start).read64
  intro j hj hit
  apply frameApart e (r := (buffers l a).input) (by simp) _ hit
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact inside e.geometry.inputValid (by change i+j < 192; have := lim i hi; omega)

theorem extentWords (s : State) :
    (extents s).read64 (work s) = 192 ∧ (extents s).read64 (work s + 8) = 32 := by
  refine ⟨?_,word_roundtrip _ _ _⟩
  rw [extents,write64_readOutside,word_roundtrip]
  intro i hi j hj eq
  rw [BitVec.add_assoc] at eq
  have diff := congrArg (· - work s) eq
  simp only [BitVec.add_comm (work s),BitVec.add_sub_cancel] at diff
  have nat := congrArg BitVec.toNat diff
  rw [BitVec.toNat_ofNat,BitVec.toNat_add,BitVec.toNat_ofNat,show (8 : Address).toNat = 8 from rfl] at nat
  omega

theorem childKeyCorrect (e : Entry os l a) :
    Quic.Layout.ARM64.key os a.child (child l.actualEntry a.cpu) =
      childKey os.profile (buffers l a) (byteAt a.cpu (configPtr a.cpu)) := by
  let s := a.cpu
  let u := child l.actualEntry s
  have ext : extentPtr u = work s := rfl
  have cfg : configPtr u = configPtr s := rfl
  have len : Quic.Layout.readWord (byteAt u (extentPtr u)) 0 = 192 := by
    rw [readWord_at,ext,show work s + BitVec.ofNat 64 0 = work s from BitVec.add_zero _]
    exact congrArg BitVec.toNat (extentWords s).1
  have out : Quic.Layout.readWord (byteAt u (extentPtr u)) 8 = 32 := by
    rw [readWord_at,ext]; exact congrArg BitVec.toNat (extentWords s).2
  change Quic.Layout.ARM64.key os a.child u = _
  simp only [Quic.Layout.ARM64.key,Quic.Layout.Registered.publicView,len,out,cfg]
  rw [if_pos (by decide),configuration e]
  cases os <;> simp only [childKey,extentOffset,OS.profile,stackBase,stackSize,BitVec.ofNat_eq_ofNat,
    BitVec.add_zero] <;> rfl

end Quic.StateSize.ARM64
