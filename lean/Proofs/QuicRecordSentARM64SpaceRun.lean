import Proofs.QuicRecordSentARM64SpaceEntry

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

private theorem spaceUnique {base : Address} {s a b : State} {left right : List Quic.Space.Registered.TraceEvent}
    (ha : Quic.Rd8.ARM64.Fetched (Quic.Space.ARM64.program base) s left a) (hb : Quic.Rd8.ARM64.Fetched (Quic.Space.ARM64.program base) s right b)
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

open Quic.Space.Registered (trace)

def spaceTrace (b : Buffers) (os : OS) :=
  trace (spaceOS os).profile (b.spaceBuffers os.profile)

theorem spaceKey (e : Loaded load a) (h : SpaceReady a s) :
    (Quic.Space.ARM64.registered (spaceOS os)).publicKey (spaceLoad os a.calls.space) s =
      a.b.spaceBuffers os.profile := by

  change Quic.Space.Registered.Public.mk (spaceLoad os a.calls.space).actualEntry
    (reg s 0) (reg s 1) s.sp ((spaceLoad os a.calls.space).actualCall + 4) = _
  rw [spaceBase e,h.input,h.output,h.held.sp,spaceReturn e]
  have stack : frameBase (buffers a) = a.b.childSP os.profile := by
    rw [Buffers.childSP,frame_eq _ os,show os.profile.stack = 0 by cases os <;> rfl]
    change a.b.fp os.profile = a.b.fp os.profile - 0
    bv_omega
  rw [stack]
  cases os <;> rfl

theorem runSpace (e : Loaded load a) (h : SpaceReady a s) (cov : coverage os) :
    ∃ t, Route engine os.profile a.b (children a) [.space (spaceTrace a.b os)] s t ∧
      Control a (accountArena a) t ∧ t.pc = a.b.entry + 192 ∧
      wordAt (bytes t.mem) (a.b.locator os.profile) = BitVec.ofNat 64 (Space.offset a.x.selected) := by

  have adm : (Quic.Space.ARM64.registered (spaceOS os)).admitted (spaceLoad os a.calls.space) s := spaceEntry e h
  obtain ⟨t,path,back,mem,_⟩ := spaceDispatch (Quic.Space.ARM64.registered (spaceOS os)) cov.2.1
    (spaceLoad os a.calls.space) s e.input.valid adm (spaceWord e h) _ (spaceKey e h)
  obtain ⟨ip,sp,live,keep,ambient⟩ := back
  change t.pc = (spaceLoad os a.calls.space).actualCall + 4 at ip
  rw [spaceReturn e] at ip
  change t.mem = s.mem.write64 (reg s 1) (BitVec.ofNat 64 (Space.offset a.x.selected)) at mem
  rw [h.output] at mem

  have ambient' : Quic.RecordAt.ARM64.ambient t = Quic.RecordAt.ARM64.ambient s := by
    have eq := congrArg Quic.RecordAt.ARM64.ambient ambient
    exact eq
  obtain ⟨control,result⟩ := locatorReturn (t := t) e h.held sp live (fun i hi => keep i hi.1 hi.2.1) ambient' mem
  refine ⟨t,.call .space (congrArg some h.pc) ⟨_,path⟩ ⟨cov,adm,path⟩ ?_,control,ip,result⟩
  rintro u ⟨_,other⟩
  exact (spaceUnique path.2 other.2 (path.1.trans other.1.symm)).1

end Quic.RecordSent.ARM64
