import Proofs.QuicRecordSentX86SpaceEntry

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

private theorem spaceUnique {base : Val} {s a b : Cpu} {left right : List Quic.Space.Registered.TraceEvent}
    (ha : Quic.Space.X86_64.Fetched base s left a) (hb : Quic.Space.X86_64.Fetched base s right b)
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
    (Quic.Space.X86_64.registered (spaceOS os)).publicKey (spaceLoad os a.calls.space) s =
      a.b.spaceBuffers os.profile := by

  change Quic.Space.Registered.Public.mk (spaceLoad os a.calls.space).actualEntry
    s.regs.rdi s.regs.rsi s.regs.rsp ((spaceLoad os a.calls.space).actualCall + 5) = _
  rw [spaceBase e,h.input,h.output,h.sp,spaceReturn e]
  cases os <;> simp only [Buffers.spaceBuffers,Buffers.childSP,Quic.RecordAt.X86_64.OS.profile,
    Profile.stack,frameBase,Buffers.fp] <;> first | rfl | congr 1 <;> bv_omega

theorem runSpace (e : Loaded load a) (h : SpaceReady a s) (cov : coverage os) :
    ∃ t, Route engine os.profile a.b (children a) [.space (spaceTrace a.b os)] s t ∧
      Control a (accountArena a) t ∧ t.rip = a.b.entry + 211 ∧
      wordAt (bytes t.mem) (a.b.locator os.profile) = BitVec.ofNat 64 (Space.offset a.x.selected) := by

  have adm : (Quic.Space.X86_64.registered (spaceOS os)).admitted (spaceLoad os a.calls.space) s := ⟨spaceEntry e h⟩
  obtain ⟨t,path,back,mem,_⟩ := spaceDispatch (Quic.Space.X86_64.registered (spaceOS os)) cov.2.1
    (spaceLoad os a.calls.space) s e.input.valid adm (spaceWord e h) _ (spaceKey e h)
  obtain ⟨ip,sp,live,keep,ambient⟩ := back
  change t.rip = (spaceLoad os a.calls.space).actualCall + 5 at ip
  rw [spaceReturn e] at ip
  change t.mem = s.mem.writeSize .q s.regs.rsi (BitVec.ofNat 64 (Space.offset a.x.selected)) at mem
  rw [h.output] at mem

  change t.regs.rsp = s.regs.rsp + 8 at sp
  rw [h.sp] at sp
  have sp' : t.regs.rsp = frameBase a.b := by rw [sp]; bv_omega

  obtain ⟨control,result⟩ := locatorReturn (t := t) e h.held sp' live keep ambient mem
  refine ⟨t,.call .space (congrArg some h.pc) ⟨_,path⟩ ⟨cov,adm,path⟩ ?_,control,ip,result⟩
  rintro u ⟨_,other⟩
  exact (spaceUnique path.2 other.2 (path.1.trans other.1.symm)).1

end Quic.RecordSent.X86_64
