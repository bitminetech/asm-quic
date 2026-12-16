import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64CCCert
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {off : Nat}

open Quic.RISCV64.WordRAM

theorem ccLoadGrant (e : Loaded l a) (fixed : CallFrame a t) {v : Address}
    (w : canWrite (buffers a) v 8) (same : CCLost.RISCV64.WordUnchanged s t (a.physical v)) :
    CCLost.RISCV64.LoadGrant (mapping a s) t v (a.physical v) := by
  have rd : canRead (buffers a) v 8 :=
    ⟨by decide,w.2.1,w.2.2.imp_right (fun st => .inr (e.geometry.stack_read st))⟩
  obtain ⟨tr,data,mask,_⟩ := e.loads t fixed v 8 rd
  refine ⟨mask,tr,?_⟩
  have fit : v.toNat+8 ≤ 2^64 := by
    rcases w.2.2 with state|stack
    · exact Nat.le_trans state.2 e.geometry.stateValid
    · exact Nat.le_trans stack.2 e.geometry.write_valid
  have eq : mappedBytes (mapping a t) v 8 = mappedBytes (mapping a s) v 8 := by
    rw [mappedWord (s := t) fit rfl,mappedWord (s := s) fit rfl]
    apply congrArg (BitVec.ofNat 64)
    apply StreamDrop.readLE_agree
    intro i hi
    have pos := same i hi
    rw [← e.writeLinear _ _ w i hi] at pos
    unfold bytes mappedBytesView
    rw [if_pos (by omega),if_pos (by omega),BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    unfold mappedRead
    rw [pos]
  rw [eq] at data
  exact data

def ccValues (a : Invocation) (s : RAMMachine) : CCLost.RISCV64.Call :=
  let p := buffers a
  ⟨s,childEntry p .congestion,connection a,slot p 112,p.state+208,frame p,linkPC p .congestion⟩

theorem CCStart.call_eq (h : CCStart a s) (e : Loaded l a) (d : Children l) :
    ccValues a s = ccCall a (d.load .congestion) s := by
  have c : s.regs.get? .x10 = some (connection a) := h.conn
  have arg : s.regs.get? .x11 = some (slot (buffers a) 112) := h.arg
  have now : s.regs.get? .x12 = some ((buffers a).state+208) := h.now
  have sp : s.regs.get? .x2 = some (frame (buffers a)) := h.sp
  dsimp only [ccCall,ccValues,reg]
  rw [c,arg,now,sp,destination (bound_calls e d),continuation_eq (bound_calls e d)]
  rfl

theorem CCStart.admit (h : CCStart a s) (e : Loaded l a) (lookup : RecordEnv a d) (z : CCEnv a d) :
    ∃ c : CCLost.RISCV64.Context, c.p = ccValues a s ∧ c.map = mapping a s ∧
      c.physical = (fun off => a.physical (connection a + off)) ∧
      CCLost.RISCV64.LoadedEntry (d.load .congestion) c := by
  let p := buffers a
  let o := ccValues a s
  have g := e.geometry
  have pc : o.base = (d.load .congestion).actualEntry := (destination (bound_calls e d) .congestion).symm
  have ret : o.target = continuation (d.load .congestion) := (continuation_eq (bound_calls e d) .congestion).symm
  have sent := g.stackArgArea e.stackAligned _ (.inl rfl)
  obtain ⟨status,mode,st,priv,tr⟩ := e.translation s h.fixed
  have size : (Region.mk o.base CCLost.RISCV64.bytes.length).Valid := by
    rw [pc]
    exact Nat.le_trans (Nat.add_le_add_left (by decide : 50 ≤ 52) _) z.installed.valid
  have separate : CCLost.Apart o.conn CCLost.connectionSize o.base 52 := by
    rw [pc]
    exact a.input.apartCode g z.installed
  have read (v : Address) (ok : CCLost.RISCV64.ReadAddress o v) : canWrite p v 8 := by
    rcases ok with rfl|rfl|rfl|rfl
    · exact ⟨by decide,sent.2.1,.inr g.index_area⟩
    · exact ⟨by decide,a.input.nowField.aligned g,.inl (a.input.nowField.area g)⟩
    · exact cc_write_scope e _ (.inl rfl)
    · exact cc_write_scope e _ (.inr (.inl rfl))
  refine ⟨⟨o,mapping a s,a.footprint,(fun off => a.physical (connection a+off)),a.physical,rfl,rfl,
    h.pc,h.conn,h.arg,h.now,h.sp,h.link,g.frame_align e.stackAligned,?_,?_,?_,?_,(e.live s h.fixed).1,
    ⟨status,st,priv⟩,?_,a.input.fullExtent g,sent.2,⟨a.input.nowField.aligned g,a.input.nowField.valid g⟩,
    size,?_,a.input.apartSlot g sent.1,a.input.apartNow g,?_,?_,?_,?_,?_,cc_distinct e⟩,
    rfl,rfl,rfl,?_⟩
  · change Sail.BitVec.access (linkPC (buffers a) .congestion) 0 = 0#1
    unfold linkPC
    rw [buffer_entry e]
    exact address_aligned e _ (by decide)
  · exact (h.fixed.1 .misa (by unfold volatileReg;decide)).symm.trans lookup.misa
  · exact (h.fixed.1 .senvcfg (by unfold volatileReg;decide)).symm.trans lookup.supervisor
  · exact (h.fixed.1 .menvcfg (by unfold volatileReg;decide)).symm.trans lookup.machine
  · exact fun t fr => ⟨mode,(lookup.ordinary s h.fixed).userMode s t mode fr tr⟩
  · exact fun i hi j hj => separate i hi j (Nat.lt_trans hj (by decide))
  · intro i member
    have even := (by decide +kernel : ∀ j ∈ CCLost.RISCV64.offsets, j%2 = 0) i member
    have aligned : o.base.toNat%4 = 0 := cc_aligned e
    apply halfword_aligned_of_toNat
    unfold CCLost.relativeAddress
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [pc];exact z.fetch s h.fixed
  · exact fun _ fr v ok same => ccLoadGrant e (cc_extend h fr) (read v ok) same
  · intro u fr v ok
    have fixed := cc_extend h fr
    have w := e.stores u fixed _ _ (cc_write_scope e v ok)
    obtain ⟨st',mode',bits,priv',tr'⟩ := e.translation u fixed
    exact ⟨w.trans,w.permit,w.data,w.unmasked,⟨st',bits,priv'⟩,(e.live u fixed).1,mode',tr'⟩
  · intro v ok j hj
    have w := cc_write_scope e v ok
    rw [← e.writeLinear _ _ w j hj]
    exact e.writesApart _ _ w j hj
  · refine ⟨pc,cc_aligned e,?_,separate,?_,h.linked e,ret⟩
    · change (Region.mk o.base 52).Valid
      rw [pc]
      exact z.installed.valid
    · change ∀ i (hi : i < CCLost.Registered.terminalPadding.length),
        mappedBytes (mapping a s) (CCLost.relativeAddress o.base (CCLost.RISCV64.bytes.length + i)) 1 =
          BitVec.ofNat 64 CCLost.Registered.terminalPadding[i].toNat
      rw [pc]
      exact z.padding s h.fixed

theorem CCStart.execute (h : CCStart a s) (e : Loaded l a) (lookup : RecordEnv a d) (z : CCEnv a d) :
    ∃ es t, CCRun a (d.load .congestion) s es t ∧ es.length ≤ 16 ∧
      ∃ c : CCLost.RISCV64.Context, c.p = ccValues a s ∧ c.map = mapping a s ∧
        c.physical = (fun off => a.physical (connection a + off)) ∧
        CCLost.RISCV64.NormalReturn c t ∧ t.mem = CCLost.RISCV64.referenceMemory c := by
  obtain ⟨c,call,map,phys,entry⟩ := h.admit e lookup z
  obtain ⟨t,run,mem,ret,bound⟩ := CCLost.RISCV64.contract c
  have init : c.p.entry = s := congrArg CCLost.RISCV64.Call.entry call
  rw [entry.base,init] at run
  have raw : ccRaw (d.load .congestion) s t :=
    ⟨cc_fetched_path run (cc_away e z entry.base),ret.1.trans (congrArg some entry.returnAddress)⟩
  have conn : reg s .x10 = connection a := by
    have eq : s.regs.get? .x10 = some (connection a) := h.conn
    rw [reg,eq];rfl
  exact ⟨_,t,⟨c,call.trans (h.call_eq e d),map,by rw [conn];exact phys,entry,rfl,run,raw⟩,
    bound,c,call,map,phys,ret,mem⟩

theorem CCRun.raw {es} (run : CCRun a l s es t) : ccRaw l s t := by
  obtain ⟨_,_,_,_,_,_,_,raw⟩ := run
  exact raw

end Quic.DetectLoss.Machine.RISCV64
