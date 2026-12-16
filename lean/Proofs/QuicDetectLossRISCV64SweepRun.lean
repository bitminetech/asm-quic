import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64FinishSpan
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


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

def sweepTrace (a : Invocation) (q : List HistoryEntry × Option SpanSweep) (now : Nat) :=
  let p := buffers a
  let mark := crossed q.1 now
  rowStartTrace p ++ (rowSweepTrace a now q.1 ++ (saveRowsTrace p ++
    (chooseTrace p q.2 (BitVec.ofNat 64 mark) ++
      (saveEndpointsTrace p ++ finishSpanTrace p (stagedSpan q.2 mark now)))))

theorem sweep_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    {pkt : Packet} (live : item.live = some pkt) (h : Tracking a s i item 348 q)
    (time : HasWord s 7 (packetTimeW a.input item)) (tail : TailRows a.input.x q.1) (bound : SpanBound q.2 pkt.timeSent) :
    ∃ t, Steps (buffers a).entry (sweepTrace a q pkt.timeSent) s t ∧
      Tracking a t i item 424 (cursorStep q pkt.timeSent) := by
  let mark := crossed q.1 pkt.timeSent
  let st := stagedSpan q.2 mark pkt.timeSent
  let result := extendSpan q.2 mark pkt.timeSent
  have stamp := (a.input.packetValues valid h.atSlot live).2.2
  have fit : pkt.timeSent < 2^64 := stamp ▸ (packetTimeW a.input item).isLt
  have word : packetTimeW a.input item = BitVec.ofNat 64 pkt.timeSent := by
    rw [← stamp,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have choice : chooseStart q.2 (BitVec.ofNat 64 mark) (packetTimeW a.input item) =
      earliestW (some st) := by
    rw [word]
    exact bound.start fit (crossed_fits _ _ fit)
  obtain ⟨u,start,hu⟩ := rowStart_run e h tail time
  obtain ⟨v,scan,hv⟩ := rowSweep_run e valid store live 0 hu
  obtain ⟨w,save,hw,send,ack⟩ := saveRows_run e hv
  obtain ⟨y,pick,hy,ts,low⟩ := choose_run e hw send ack
  have first : HasWord y 5 (earliestW (some st)) := by
    rw [← choice];exact low
  have last : HasWord y 7 (lastW (some st)) := by
    rw [word] at ts;exact ts
  obtain ⟨z,write,hz,hi,lo⟩ := saveEndpoints_run e (st := st) hy first last rfl
  obtain ⟨t,finish,ht⟩ := finishSpan_run e (result := result) hz lo hi rfl rfl (bound.finish fit mark)
  rw [cursor_next]
  exact ⟨t,start.append (scan.append (save.append (pick.append (write.append finish)))),ht⟩

end Quic.DetectLoss.Machine.RISCV64
