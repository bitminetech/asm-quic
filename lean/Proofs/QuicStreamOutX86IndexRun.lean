import Proofs.QuicStreamIndexX86
import Proofs.QuicStreamOutX86IndexGrant

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.StreamFree.Registered (written subvalid)
variable {s t : Cpu}

def lookupKey (b : Buffers) : StreamIndex.Registered.Public :=
  ⟨b.child .index,tablePtr b,indexInput .linuxX86 b,indexOutput .linuxX86 b,
    childSP .linuxX86 b,resume b .lookup⟩

def lookupTrace (b : Buffers) := StreamIndex.Registered.trace .linuxX86 (lookupKey b)

theorem lookupLength (b : Buffers) : (lookupTrace b).length = 7 := rfl

theorem indexDeterministic {base : Val} {s a b : Cpu} {left right : List StreamIndex.Registered.TraceEvent}
    (ha : StreamIndex.X86_64.Fetched base s left a) (hb : StreamIndex.X86_64.Fetched base s right b)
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

structure IndexResult (a : Invocation os) (s t : Cpu) : Prop where
  pc : t.rip = resume a.b .lookup
  sp : t.regs.rsp = s.regs.rsp + 8
  live : t.ms = none
  kept : StreamIndex.X86_64.nonvolatile t = StreamIndex.X86_64.nonvolatile s
  ambient : StreamIndex.X86_64.ambient t = StreamIndex.X86_64.ambient s
  memory : t.mem = s.mem.writeSize .q (indexOutput os.profile a.b)
    (a.b.q.slot.toBitVec.setWidth 64)
  status : t.regs.rax = 0

theorem replayIndex (e : Loaded l a) (h : LiveIndex a s) (grant : indexGrant os a s) :
    ∃ t, indexRun a s (lookupTrace a.b) t ∧ IndexResult a s t ∧
      StreamIndex.Registered.Footprint os.profile (lookupKey a.b) := by
  have dest := indexTarget e
  have ret : resume a.b .lookup = (a.calls (indexSite os.profile)).actualCall + 5 := by
    have r : resume a.b .lookup = continuation (a.calls (indexSite os.profile)) := resume_eq e _
    rw [continuation,show os.profile.callLength = 5 by cases os <;> rfl] at r
    exact r
  have table : s.regs.rdi = tablePtr a.b := h.table
  have input : s.regs.rsi = indexInput os.profile a.b := h.input
  have output : s.regs.rdx = indexOutput os.profile a.b := h.output
  have value : (StreamIndex.X86_64.input s).word = a.b.q.slot.toBitVec.setWidth 64 := by
    unfold StreamIndex.Registered.Input.word StreamIndex.X86_64.input
    rw [table,input]
    dsimp only
    rw [(h.values e).1,(h.values e).2]
    exact e.geometry.inverse
  cases os
  case linux =>
    let load := a.calls (indexSite (Quic.HeapAlloc.X86_64.OS.profile .linux))
    have key : (StreamIndex.X86_64.registered .linux).publicKey load s = lookupKey a.b := by
      change StreamIndex.Registered.Public.mk load.actualEntry (s.regs.rdi)
        (s.regs.rsi) (s.regs.rdx) s.regs.rsp (load.actualCall + 5) = _
      unfold load
      rw [table,input,output,h.sp,← ret,← dest]
      rfl
    obtain ⟨t,run,status,⟨pc,sp,live,kept,amb⟩,post,safe⟩ :=
      indexReplay (StreamIndex.X86_64.registered .linux) StreamIndex.X86_64.linux_equal load s grant
    rw [key] at run safe
    have mem : t.mem = s.mem.writeSize .q (s.regs.rdx) (StreamIndex.X86_64.input s).word := post.1
    rw [output,value] at mem
    exact ⟨t,run,⟨pc.trans ret.symm,sp,live,kept,amb,mem,Option.some.inj status⟩,safe⟩
  case windows =>
    let load := a.calls (indexSite (Quic.HeapAlloc.X86_64.OS.profile .windows))
    have key : (StreamIndex.X86_64.registered .windows).publicKey load s = lookupKey a.b := by
      change StreamIndex.Registered.Public.mk load.actualEntry (s.regs.rdi)
        (s.regs.rsi) (s.regs.rdx) s.regs.rsp (load.actualCall + 5) = _
      unfold load
      rw [table,input,output,h.sp,← ret,← dest]
      rfl
    obtain ⟨t,run,status,⟨pc,sp,live,kept,amb⟩,post,safe⟩ :=
      indexReplay (StreamIndex.X86_64.registered .windows) StreamIndex.X86_64.windows_equal load s grant
    rw [key] at run safe
    have mem : t.mem = s.mem.writeSize .q (s.regs.rdx) (StreamIndex.X86_64.input s).word := post.1
    rw [output,value] at mem
    exact ⟨t,run,⟨pc.trans ret.symm,sp,live,kept,amb,mem,Option.some.inj status⟩,safe⟩
  case macos =>
    let load := a.calls (indexSite (Quic.HeapAlloc.X86_64.OS.profile .macos))
    have key : (StreamIndex.X86_64.registered .macos).publicKey load s = lookupKey a.b := by
      change StreamIndex.Registered.Public.mk load.actualEntry (s.regs.rdi)
        (s.regs.rsi) (s.regs.rdx) s.regs.rsp (load.actualCall + 5) = _
      unfold load
      rw [table,input,output,h.sp,← ret,← dest]
      rfl
    obtain ⟨t,run,status,⟨pc,sp,live,kept,amb⟩,post,safe⟩ :=
      indexReplay (StreamIndex.X86_64.registered .macos) StreamIndex.X86_64.macos_equal load s grant
    rw [key] at run safe
    have mem : t.mem = s.mem.writeSize .q (s.regs.rdx) (StreamIndex.X86_64.input s).word := post.1
    rw [output,value] at mem
    exact ⟨t,run,⟨pc.trans ret.symm,sp,live,kept,amb,mem,Option.some.inj status⟩,safe⟩

theorem runIndex (e : Loaded l a) (img : IndexImage a) (rest : Children Cpu)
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

end Quic.StreamOut.X86_64
