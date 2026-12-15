import Proofs.QuicStreamAdvanceRISCV64Endpoints
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

theorem removePlatform (e : Loaded l a) (srv : Services a d) (ctl : Control a s)
    (cap : (R.capacity (removeContext a d s)).toNat = 6) :
    R.Platform (removeContext a d s) := by
  let c := removeContext a d s
  have hbase : d.actualEntry.toNat % 4 = 0 := by
    rw [d.entryIdentity,srv.linked.1,d.elfFixed (Or.inr (Or.inr rfl))]
    decide
  have head := list_store e
  have h0 := ctl.call
  refine ⟨Or.inr cap, halfword_aligned_of_toNat d.actualEntry (by omega),head.1.2.1,?_,?_,?_,?_,?_,
    (e.live s h0).1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change ((buffers a).sp - 32).toNat % 8 = 0
    rw [request_addr]
    exact request_aligned e
  · exact (h0.keep .misa (by simp [ScratchRegister]) (by decide) (by decide)).symm.trans srv.misa
  · exact (h0.keep .senvcfg (by simp [ScratchRegister]) (by decide) (by decide)).symm.trans srv.supervisor
  · exact (h0.keep .menvcfg (by simp [ScratchRegister]) (by decide) (by decide)).symm.trans srv.machine
  · obtain ⟨bits,_,hs,hp,_⟩ := e.translation s h0
    exact ⟨bits,hs,hp⟩
  · intro t fr
    obtain ⟨_,mode,_,_,tr⟩ := e.translation t (removal_frame ctl fr)
    exact ⟨mode,tr⟩
  · intro t off fr site
    exact srv.fetch t (removal_frame ctl fr) off site
  · intro t v fr cond
    have read : canRead (buffers a) v 8 := by
      rcases cond with arg | cell
      · exact request_mem e arg
      · rw [cap] at cell
        exact (removeWord e cell).1
    obtain ⟨tr,data,plain,_⟩ := e.loads t (removal_frame ctl fr) _ _ read
    exact ⟨plain,⟨_,tr,data⟩⟩
  · intro t fr
    have byte : canRead (buffers a) (listAddress a) 1 :=
      ⟨Or.inl rfl,Nat.mod_one _,Or.inl (list_head e.geometry (tableFit a))⟩
    obtain ⟨tr,data,plain,_⟩ := e.loads t (removal_frame ctl fr) _ _ byte
    exact ⟨plain,⟨_,tr,data⟩⟩
  · intro t fr
    exact srv.byteWrite t (removal_frame ctl fr)
  · have apart := state_physical e head.1 head.2 (i := 0) (by decide)
    simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using apart
  · intro t v fr cell
    rw [cap] at cell
    exact removeWordGrant e (removal_frame ctl fr) (removeWord e cell).2.1
  · intro v cell i hi
    rw [cap] at cell
    obtain ⟨_,write,valid⟩ := removeWord e cell
    have apart := state_physical e write valid hi
    rw [e.writeLinear v _ write i hi] at apart
    exact apart

end Quic.StreamAdvance.RISCV64
