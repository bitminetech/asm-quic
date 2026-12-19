import Proofs.QuicFrameNewCidEffect
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64CopyStart

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

variable {h : Prefix} {d : Controls} {id off : Nat} {m : Bytes}

def installLog (p : Buffers) (h : Prefix) (off : Nat) :=
  padLog p off ++ idStartLog p ++ idRunLog p (h.cursor+1) (off+8) h.size ++
  tokenStartLog p ++ tokenRunLog p (h.cursor+1+h.size) (off+40) 16 ++ commitLog p

theorem installRecord (e : Loaded load a) (z : Complete h a.b.stop)
    (pkt : PacketSame a.b m (original a)) (space : off+56 ≤ 2520) (aligned : off % 8 = 0)
    (q : Destination a h d id m off s) (pc : At (a := a) load s 368) :
    ∃ t, Runs a (installLog a.b h off) s t ∧ Done 0 a
      (report a.b (saveDecision a.b (installed a.b (original a) m h off)
        (max d.floor h.prior) id) 0 (h.cursor+1+h.size+16)) t := by
  have fits := z.fits
  unfold Fits at fits
  obtain ⟨u,r,qu,pu⟩ := padRecord e space aligned q pc
  obtain ⟨v,b,qv,pv⟩ := idStart e qu pu
  have first := pkt.pad e.geometry off h space
  obtain ⟨w,c,qw,pw⟩ := idRun e first (by omega) (by omega) (by omega) (by omega) qv pv
  obtain ⟨y,k,qy,py⟩ := tokenStart e qw pw
  have second := first.copy e.geometry (h.cursor+1) (off+8) h.size (by omega)
  obtain ⟨x,j,qx,px⟩ := tokenRun e second (by omega) (by omega) (by decide) (by decide) qy py
  obtain ⟨t,last,out⟩ := commitReturn e qx.committing px
  exact ⟨t,((((r.append b).append c).append k).append j).append last,out⟩

def fillLog (p : Buffers) (h : Prefix) := spareLog p ++ installLog p h 160

theorem fillRecord (e : Loaded load a) (z : Complete h a.b.stop)
    (pkt : PacketSame a.b m (original a))
    (q : Planned a h d id m s) (pc : At (a := a) load s 364) :
    ∃ t, Runs a (fillLog a.b h) s t ∧ Done 0 a
      (report a.b (saveDecision a.b (installed a.b (original a) m h 160)
        (max d.floor h.prior) id) 0 (h.cursor+1+h.size+16)) t := by
  obtain ⟨u,r,qu,pu⟩ := spareTarget e q pc
  obtain ⟨t,b,out⟩ := installRecord e z pkt (off := 160) (by decide) (by decide) qu pu
  exact ⟨t,r.append b,out⟩

end Quic.FrameNewCid.RISCV64
