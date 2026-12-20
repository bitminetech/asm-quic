import Proofs.QuicAppFramesIndexReplay
import Proofs.QuicStreamAtARM64
import Proofs.QuicAppFramesARM64IndexGrant

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.StreamFree.Registered (written subvalid)
variable {s t : Arm64.State}

open Quic.StreamFree.Registered (wordAt)
variable {x : Slot} {m : Bytes}

theorem indexDeterministic {base : Address} {s a b : Arm64.State} {left right : List StreamAt.Registered.TraceEvent}
    (ha : Quic.Rd8.ARM64.Fetched (StreamAt.ARM64.program base) s left a) (hb : Quic.Rd8.ARM64.Fetched (StreamAt.ARM64.program base) s right b)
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

structure IndexResult (x : Slot) (a : Invocation os) (s t : Arm64.State) : Prop where
  pc : t.pc = resume a.b .lookup
  sp : t.sp = s.sp
  live : t.status = .Running
  kept : ∀ i : BitVec 5, i ≠ 0 → i ≠ 3 → i ≠ 4 → i ≠ 5 → t.regs.read i = s.regs.read i
  ambient : StreamAt.ARM64.ambient t = StreamAt.ARM64.ambient s
  memory : t.mem = s.mem.write64 (indexOutput os.profile a.b)
    (BitVec.ofNat 64 (a.b.streamOffset x.index))
  status : StreamAt.ARM64.tablePtr t = 0

theorem replayIndex (e : Loaded l a) (h : AtLookup a m x s)
    (val : wordAt m (tablePtr a.b) = BitVec.ofNat 64 a.b.table)
    (grant : IndexLoaded os (a.calls (indexSite os.profile)) s) :
    ∃ t, (indexLog os.profile a.b a.calls).length = 8 ∧
      Rd8.ARM64.Fetched (StreamAt.ARM64.program (a.b.child .index)) s
        (indexLog os.profile a.b a.calls) t ∧ IndexResult x a s t ∧
      StreamAt.Registered.Footprint os.profile (indexKey os.profile a.b a.calls) := by
  have dest := indexTarget e.located
  have ret : resume a.b .lookup = (a.calls (indexSite os.profile)).actualCall + 4 := by
    have r : resume a.b .lookup = continuation (a.calls (indexSite os.profile)) := resume_eq e _
    rw [continuation,show os.profile.callLength = 4 by cases os <;> rfl] at r
    exact r
  have table : StreamAt.ARM64.tablePtr s = tablePtr a.b := h.table
  have input : StreamAt.ARM64.indexPtr s = indexInput os.profile a.b := h.input
  have output : StreamAt.ARM64.outputPtr s = indexOutput os.profile a.b := h.output
  have value : (StreamAt.ARM64.input s).word = BitVec.ofNat 64 (a.b.streamOffset x.index) := by
    unfold StreamAt.Registered.Input.word StreamAt.ARM64.input
    rw [table,input]
    dsimp only
    rw [(h.values e val).1,(h.values e val).2]
    exact indexResult e.geometry x.index
  cases os
  case linux =>
    let load := a.calls (indexSite (Quic.HeapAlloc.ARM64.OS.profile .linux))
    have key : (StreamAt.ARM64.registered .linux).publicKey load s = indexKey .linuxArm a.b a.calls := by
      change StreamAt.Registered.Public.mk load.actualEntry (StreamAt.ARM64.tablePtr s)
        (StreamAt.ARM64.indexPtr s) (StreamAt.ARM64.outputPtr s) s.sp (load.actualCall + 4) = _
      unfold load
      rw [table,input,output,h.sp,dest]
      rfl
    obtain ⟨t,run,status,⟨pc,sp,live,kept,amb⟩,post,safe⟩ :=
      indexReplay (StreamAt.ARM64.registered .linux) StreamAt.ARM64.linux_equal load s grant
    rw [key] at run safe
    have mem : t.mem = s.mem.write64 (StreamAt.ARM64.outputPtr s) (StreamAt.ARM64.input s).word := post.1
    rw [output,value] at mem
    have tgt : load.actualEntry = a.b.child .index := dest
    refine ⟨t,run.1,?_,⟨pc.trans ret.symm,sp,live,kept,amb,mem,Option.some.inj status⟩,safe⟩
    rw [← tgt];exact run.2
  case windows =>
    let load := a.calls (indexSite (Quic.HeapAlloc.ARM64.OS.profile .windows))
    have key : (StreamAt.ARM64.registered .windows).publicKey load s = indexKey .windowsArm a.b a.calls := by
      change StreamAt.Registered.Public.mk load.actualEntry (StreamAt.ARM64.tablePtr s)
        (StreamAt.ARM64.indexPtr s) (StreamAt.ARM64.outputPtr s) s.sp (load.actualCall + 4) = _
      unfold load
      rw [table,input,output,h.sp,dest]
      rfl
    obtain ⟨t,run,status,⟨pc,sp,live,kept,amb⟩,post,safe⟩ :=
      indexReplay (StreamAt.ARM64.registered .windows) StreamAt.ARM64.windows_equal load s grant
    rw [key] at run safe
    have mem : t.mem = s.mem.write64 (StreamAt.ARM64.outputPtr s) (StreamAt.ARM64.input s).word := post.1
    rw [output,value] at mem
    have tgt : load.actualEntry = a.b.child .index := dest
    refine ⟨t,run.1,?_,⟨pc.trans ret.symm,sp,live,kept,amb,mem,Option.some.inj status⟩,safe⟩
    rw [← tgt];exact run.2
  case macos =>
    let load := a.calls (indexSite (Quic.HeapAlloc.ARM64.OS.profile .macos))
    have key : (StreamAt.ARM64.registered .macos).publicKey load s = indexKey .macosArm a.b a.calls := by
      change StreamAt.Registered.Public.mk load.actualEntry (StreamAt.ARM64.tablePtr s)
        (StreamAt.ARM64.indexPtr s) (StreamAt.ARM64.outputPtr s) s.sp (load.actualCall + 4) = _
      unfold load
      rw [table,input,output,h.sp,dest]
      rfl
    obtain ⟨t,run,status,⟨pc,sp,live,kept,amb⟩,post,safe⟩ :=
      indexReplay (StreamAt.ARM64.registered .macos) StreamAt.ARM64.macos_equal load s grant
    rw [key] at run safe
    have mem : t.mem = s.mem.write64 (StreamAt.ARM64.outputPtr s) (StreamAt.ARM64.input s).word := post.1
    rw [output,value] at mem
    have tgt : load.actualEntry = a.b.child .index := dest
    refine ⟨t,run.1,?_,⟨pc.trans ret.symm,sp,live,kept,amb,mem,Option.some.inj status⟩,safe⟩
    rw [← tgt];exact run.2

theorem runIndex (e : Loaded l a) (img : IndexImage a) (rest : Children Arm64.State)
    (h : AtLookup a m x s) (hx : x ∈ a.b.slots)
    (val : wordAt m (tablePtr a.b) = BitVec.ofNat 64 a.b.table) :
    ∃ t, Route engine os.profile a.b (indexChildren a rest)
      [.nested .index (.inl (indexLog os.profile a.b a.calls))] s t ∧ IndexResult x a s t := by
  have grant := h.granted e img hx val
  obtain ⟨t,len,run,post,safe⟩ := replayIndex e h val grant
  refine ⟨t,.call .index (Call.lookup.present _) (congrArg some h.pc)
    ⟨_,len,run⟩ ⟨grant,len,run,safe⟩ ?_,post⟩
  rintro u ⟨log,size,alt⟩
  exact (indexDeterministic run alt (len.trans size.symm)).1

end Quic.AppFrames.ARM64
