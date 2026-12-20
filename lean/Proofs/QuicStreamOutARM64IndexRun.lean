import Proofs.QuicStreamIndexARM64
import Proofs.QuicStreamOutARM64IndexGrant

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.StreamFree.Registered (written subvalid)
variable {s t : Arm64.State}

def lookupKey (b : Buffers) : StreamIndex.Registered.Public :=
  ⟨b.child .index,tablePtr b,indexInput .linuxArm b,indexOutput .linuxArm b,
    childSP .linuxArm b,resume b .lookup⟩

def lookupTrace (b : Buffers) := StreamIndex.Registered.trace .linuxArm (lookupKey b)

theorem lookupLength (b : Buffers) : (lookupTrace b).length = 10 := rfl

theorem indexDeterministic {base : Address} {s a b : Arm64.State} {left right : List StreamIndex.Registered.TraceEvent}
    (ha : Quic.Rd8.ARM64.Fetched (StreamIndex.ARM64.program base) s left a) (hb : Quic.Rd8.ARM64.Fetched (StreamIndex.ARM64.program base) s right b)
    (len : left.length = right.length) : a = b ∧ left = right := by
  induction ha generalizing right b with
  | done => cases hb <;> simp_all
  | next _ instruction _ ih =>
    cases hb with
    | done => simp at len
    | next _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih remaining (Nat.succ.inj len)
      exact ⟨rfl, rfl⟩

structure IndexResult (a : Invocation os) (s t : Arm64.State) : Prop where
  pc : t.pc = resume a.b .lookup
  sp : t.sp = s.sp
  live : t.status = .Running
  kept : ∀ i : BitVec 5, i ≠ 0 → i ≠ 3 → i ≠ 4 → i ≠ 5 → t.regs.read i = s.regs.read i
  ambient : StreamIndex.ARM64.ambient t = StreamIndex.ARM64.ambient s
  memory : t.mem = s.mem.write64 (indexOutput os.profile a.b)
    (a.b.q.slot.toBitVec.setWidth 64)
  status : StreamIndex.ARM64.tablePtr t = 0

theorem replayIndex (e : Loaded l a) (h : LiveIndex a s) (grant : indexGrant os a s) :
    ∃ t, indexRun a s (lookupTrace a.b) t ∧ IndexResult a s t ∧
      StreamIndex.Registered.Footprint os.profile (lookupKey a.b) := by
  have dest := indexTarget e
  have ret : resume a.b .lookup = (a.calls (indexSite os.profile)).actualCall + 4 := by
    have r : resume a.b .lookup = continuation (a.calls (indexSite os.profile)) := resume_eq e _
    rw [continuation,show os.profile.callLength = 4 by cases os <;> rfl] at r
    exact r
  have table : StreamIndex.ARM64.tablePtr s = tablePtr a.b := h.table
  have input : StreamIndex.ARM64.indexPtr s = indexInput os.profile a.b := h.input
  have output : StreamIndex.ARM64.outputPtr s = indexOutput os.profile a.b := h.output
  have value : (StreamIndex.ARM64.input s).word = a.b.q.slot.toBitVec.setWidth 64 := by
    unfold StreamIndex.Registered.Input.word StreamIndex.ARM64.input
    rw [table,input]
    dsimp only
    rw [(h.values e).1,(h.values e).2]
    exact e.geometry.inverse
  cases os
  case linux =>
    let load := a.calls (indexSite (Quic.HeapAlloc.ARM64.OS.profile .linux))
    have key : (StreamIndex.ARM64.registered .linux).publicKey load s = lookupKey a.b := by
      change StreamIndex.Registered.Public.mk load.actualEntry (StreamIndex.ARM64.tablePtr s)
        (StreamIndex.ARM64.indexPtr s) (StreamIndex.ARM64.outputPtr s) s.sp (load.actualCall + 4) = _
      unfold load
      rw [table,input,output,h.sp,← ret,← dest]
      rfl
    obtain ⟨t,run,status,⟨pc,sp,live,kept,amb⟩,post,safe⟩ :=
      indexReplay (StreamIndex.ARM64.registered .linux) StreamIndex.ARM64.linux_equal load s grant
    rw [key] at run safe
    have mem : t.mem = s.mem.write64 (StreamIndex.ARM64.outputPtr s) (StreamIndex.ARM64.input s).word := post.1
    rw [output,value] at mem
    exact ⟨t,run,⟨pc.trans ret.symm,sp,live,kept,amb,mem,Option.some.inj status⟩,safe⟩
  case windows =>
    let load := a.calls (indexSite (Quic.HeapAlloc.ARM64.OS.profile .windows))
    have key : (StreamIndex.ARM64.registered .windows).publicKey load s = lookupKey a.b := by
      change StreamIndex.Registered.Public.mk load.actualEntry (StreamIndex.ARM64.tablePtr s)
        (StreamIndex.ARM64.indexPtr s) (StreamIndex.ARM64.outputPtr s) s.sp (load.actualCall + 4) = _
      unfold load
      rw [table,input,output,h.sp,← ret,← dest]
      rfl
    obtain ⟨t,run,status,⟨pc,sp,live,kept,amb⟩,post,safe⟩ :=
      indexReplay (StreamIndex.ARM64.registered .windows) StreamIndex.ARM64.windows_equal load s grant
    rw [key] at run safe
    have mem : t.mem = s.mem.write64 (StreamIndex.ARM64.outputPtr s) (StreamIndex.ARM64.input s).word := post.1
    rw [output,value] at mem
    exact ⟨t,run,⟨pc.trans ret.symm,sp,live,kept,amb,mem,Option.some.inj status⟩,safe⟩
  case macos =>
    let load := a.calls (indexSite (Quic.HeapAlloc.ARM64.OS.profile .macos))
    have key : (StreamIndex.ARM64.registered .macos).publicKey load s = lookupKey a.b := by
      change StreamIndex.Registered.Public.mk load.actualEntry (StreamIndex.ARM64.tablePtr s)
        (StreamIndex.ARM64.indexPtr s) (StreamIndex.ARM64.outputPtr s) s.sp (load.actualCall + 4) = _
      unfold load
      rw [table,input,output,h.sp,← ret,← dest]
      rfl
    obtain ⟨t,run,status,⟨pc,sp,live,kept,amb⟩,post,safe⟩ :=
      indexReplay (StreamIndex.ARM64.registered .macos) StreamIndex.ARM64.macos_equal load s grant
    rw [key] at run safe
    have mem : t.mem = s.mem.write64 (StreamIndex.ARM64.outputPtr s) (StreamIndex.ARM64.input s).word := post.1
    rw [output,value] at mem
    exact ⟨t,run,⟨pc.trans ret.symm,sp,live,kept,amb,mem,Option.some.inj status⟩,safe⟩

theorem runIndex (e : Loaded l a) (img : IndexImage a) (rest : Children Arm64.State)
    (h : LiveIndex a s) :
    ∃ t, Route engine os.profile a.b (indexChild a rest)
      [.nested .index (.inl (lookupTrace a.b))] s t ∧ IndexResult a s t ∧
      StreamIndex.Registered.Footprint os.profile (lookupKey a.b) := by
  have grant := grantIndex e img h
  obtain ⟨t,run,post,safe⟩ := replayIndex e h grant
  refine ⟨t,.call .index (Call.lookup.present _) (congrArg some h.pc)
    ⟨_,run⟩ ⟨grant,run⟩ ?_,post,safe⟩
  rintro u ⟨xs,other⟩
  exact (indexDeterministic run.2 other.2 (run.1.trans other.1.symm)).1

end Quic.StreamOut.ARM64
