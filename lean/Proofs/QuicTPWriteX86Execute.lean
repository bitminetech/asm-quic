import Proofs.QuicTPWriteX86Entry
import Proofs.QuicTPIntX86_64Baseline
import Proofs.QuicTPWriteX86Access
import Proofs.QuicTPWriteRoute

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : Varint}

structure Certificate {os : OS} (a : Invocation os) (k : Fin 6) (s : Cpu)
    (c : TPInt.X86_64.RegisteredTarget.Call (profile os)) : Prop where
  initial : c.s = s
  base : c.load.base = a.b.child .integer
  slide : c.load.slide = a.caller.slide
  site : c.load.edge.site = (a.calls k).linkedCall
  target : c.load.ret = continuation (a.calls k)
  lease : c.lease = loan os.profile a.b (exec a)

theorem Prepared.call (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a) :
    ∃ c, Certificate a k s c := by
  obtain ⟨load,d⟩ := h.ticketFor e z
  refine ⟨⟨s,load,loan os.profile a.b (exec a),?_,?_,?_,?_,d.text⟩,
    rfl,d.base,d.slide,d.site,d.target,rfl⟩
  · rw [d.base]
    exact h.entry e z
  · exact h.link.trans d.target.symm
  · rw [d.base,h.link]
    exact e.away k
  · rw [h.sp,h.arg,h.value,h.cap,h.out]
    exact d.rights

variable {c : TPInt.X86_64.RegisteredTarget.Call (profile os)} {log : CallLog}

theorem Prepared.contents (h : Prepared a k key v s) (d : Certificate a k s c) :
    let i := TPInt.X86_64.RegisteredTarget.inputs c
    i.id.toNat = key.val ∧ i.value.toNat = v.val ∧ i.cap.toNat = 17 := by
  simp only [TPInt.X86_64.RegisteredTarget.inputs,d.initial,h.arg,h.value,h.cap,
    h.idWord,h.valueWord,h.available,BitVec.toNat_ofNat]
  have cap : (17 : Address).toNat = 17 := rfl
  have := key.isLt
  have := v.isLt
  omega

theorem Certificate.route (d : Certificate a k s c) (h : Prepared a k key v s)
    (w : TPInt.Registered.Witness (TPInt.X86_64.RegisteredTarget.model (profile os)) c t log) :
    Route engine os.profile a.b (children a) [.nested .integer log] s t := by
  have run : TPInt.X86_64.Returned c.load.base c.s t := w.first
  rw [d.initial,d.base] at run
  exact .call .integer (congrArg some h.pc) run
    ⟨k,c,d.initial,d.base,d.slide,d.site,d.target,d.lease,w⟩
    (fun _ alt => Quic.SetLossTimer.RFC9002.First.unique run alt)

structure Reports {os : OS} (a : Invocation os) (k : Fin 6) (key v : Varint)
    (log : CallLog) : Prop where
  witness : ∃ (c : TPInt.X86_64.RegisteredTarget.Call (profile os)) (s t : Cpu),
    Prepared a k key v s ∧ Certificate a k s c ∧
    TPInt.Registered.Witness (TPInt.X86_64.RegisteredTarget.model (profile os)) c t log

theorem Reports.limit (r : Reports a k key v log) : charge log ≤ 320 := by
  obtain ⟨c,s,t,h,d,w⟩ := r.witness
  have cost := w.bound
  cases os <;> exact cost

theorem Prepared.execute (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a) :
    ∃ (t : Cpu) (log : CallLog) (c : TPInt.X86_64.RegisteredTarget.Call (profile os)),
      Certificate a k s c ∧ TPInt.Registered.Witness (TPInt.X86_64.RegisteredTarget.model (profile os)) c t log ∧
      Reports a k key v log ∧ Route engine os.profile a.b (children a) [.nested .integer log] s t := by
  obtain ⟨c,d⟩ := h.call e z
  obtain ⟨t,log,w⟩ := TPInt.X86_64.RegisteredTarget.total (profile os) c
  exact ⟨t,log,c,d,w,⟨c,s,t,h,d,w⟩,d.route h w⟩

end Quic.TPWrite.X86_64
