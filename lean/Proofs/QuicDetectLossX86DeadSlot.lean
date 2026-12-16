import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86LiveTest
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat} {item : Expected.Slot}

theorem Visiting.kept (h : Visiting a s i item off) (valid : a.input.x.space ≤ 2)
    (skip : retireSlot a.input.x item = false) (timer : deadline a.input.x (i+1) = deadline a.input.x i) :
    Scanning a s (i+1) off := by
  have more := (List.getElem?_eq_some_iff.mp h.atSlot).1
  have stays (packet : Packet) (live : item.live = some packet) : clearSlot a.input.x packet = false := by
    simpa [retireSlot,live] using skip
  obtain ⟨lost,sweep⟩ := prefix_no_loss a.input.x i item h.atSlot stays
  have prog := Progress.unchanged (a := a.input) h.progress valid h.atSlot skip timer
  have latest : latestLossW a.input.x (i+1) = latestLossW a.input.x i := by
    unfold latestLossW;rw [lost]
  refine ⟨h.toControl,h.pc,more,prog,h.base,h.index,h.connPtr,h.ptr,h.number,
    h.delay,h.cutoff,?_,h.cursor,?_,?_,?_,?_,?_⟩
  · rw [latest];exact h.latest
  · rw [sweep];exact h.first
  · rw [sweep];exact h.last
  · rw [sweep];exact h.span
  · rw [sweep];exact h.history
  · rw [sweep];exact h.remaining

def inspectTrace (p : Buffers) (item : Expected.Slot) :=
  slotPtrTrace p ++ (advanceTrace p ++ (infoTrace p (slotPtr p item) ++ liveTestTrace p))

theorem inspect_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    (atSlot : a.input.x.occupied[i]? = some item) (h : Scanning a s i 332)
    (word : getWork (buffers a) s.mem 8 = BitVec.ofNat 64 item.offset) :
    ∃ t, Steps (buffers a).entry (inspectTrace (buffers a) item) s t ∧
      Visiting a t i item (if item.live = none then 291 else 358) ∧ t.regs.rcx = infoW a.input item := by
  obtain ⟨u,ptr,hu,addr⟩ := slotPtr_run e targets h word
  obtain ⟨v,inc,hv⟩ := advance_run e targets atSlot hu addr
  obtain ⟨w,read,hw,info⟩ := info_run e targets valid store hv
  obtain ⟨t,test,ht,result⟩ := liveTest_run e targets valid hw info
  exact ⟨t,ptr.append (inc.append (read.append test)),ht,result⟩

theorem through_live (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    {d : Children l} (z : RecordEnv a d) (atSlot : a.input.x.occupied[i]? = some item) (h : Scanning a s i 291) :
    ∃ u v t, Steps (buffers a).entry (recordSetup (buffers a) (connection a)) s u ∧ RecordStart a u i ∧
      RecordRun (d.load .record) u (recordTrace a) v ∧ Steps (buffers a).entry (inspectTrace (buffers a) item) v t ∧
      Visiting a t i item (if item.live = none then 291 else 358) ∧ t.regs.rcx = infoW a.input item := by
  obtain ⟨u,start,hu⟩ := record_start e targets valid (List.getElem?_eq_some_iff.mp atSlot).1 h
  obtain ⟨v,call,hv,word⟩ := hu.resume e z valid atSlot
  obtain ⟨t,test,ht,info⟩ := inspect_run e targets valid store atSlot hv word
  exact ⟨u,v,t,start,hu,call,test,ht,info⟩

theorem dead_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    {d : Children l} (z : RecordEnv a d) (atSlot : a.input.x.occupied[i]? = some item)
    (dead : item.live = none) (h : Scanning a s i 291) :
    ∃ u v t, Steps (buffers a).entry (recordSetup (buffers a) (connection a)) s u ∧ RecordStart a u i ∧
      RecordRun (d.load .record) u (recordTrace a) v ∧ Steps (buffers a).entry (inspectTrace (buffers a) item) v t ∧
      Scanning a t (i+1) 291 := by
  obtain ⟨u,v,t,start,hu,call,test,ht,_⟩ := through_live e targets valid store z atSlot h
  rw [if_pos dead] at ht
  obtain ⟨kept,timer⟩ := dead_result a.input.x atSlot dead
  exact ⟨u,v,t,start,hu,call,test,ht.kept valid kept timer⟩

end Quic.DetectLoss.Machine.X86_64
