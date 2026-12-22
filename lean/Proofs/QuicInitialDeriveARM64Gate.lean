import Proofs.QuicInitialDeriveWindow
import Proofs.QuicInitialDeriveARM64Issued

namespace Quic.InitialDerive.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Address}


theorem workNat (e : Entry os base s) : (work s).toNat = s.sp.toNat-400 :=
  minusNat s.sp 400 (by have := e.room;omega)

theorem ForExpand.low (r : ForExpand base s t side ra done) :
    Quic.ExpandLabel.ARM64.bottom t = spot s 96 := by
  rw [Quic.ExpandLabel.ARM64.bottom,r.sp,workSpot]
  unfold spot atByte;bv_omega

theorem ForExpand.entry (r : ForExpand base s t side ra done) (e : Entry os base s)
    (g : Grants os base s) : Quic.ExpandLabel.ARM64.Entry os (expandPC base) t := by
  have h := g.expand t (r.available e) side r.args
  refine ⟨r.pc,r.live,workAlign e r.sp,?_,?_,
    h.secretRead,h.labelRead,h.contextRead,h.outputWrite,h.codeEnd,
    h.code,h.codeFree,h.copyExtent,h.copyLoaded,h.copyFree,
    h.stackRead,h.stackWrite,h.shaExtent,h.shaLoaded,h.shaFree,h.crypto⟩
  · rw [r.sp,workNat e];have := e.room;omega
  · rw [r.low,r.args];exact (armLayout e.stack).expandArgs e.buffers side

theorem ForDerive.low (r : ForDerive base s t side ra done) :
    Quic.DeriveKeys.ARM64.bottom t = bottom s := by
  rw [Quic.DeriveKeys.ARM64.bottom,r.sp,workSpot]
  unfold spot atByte;bv_omega

theorem ForDerive.entry (r : ForDerive base s t side ra done) (e : Entry os base s)
    (g : Grants os base s) (le : done.length ≤ 96) :
    Quic.DeriveKeys.ARM64.Entry (derivePC base) t ∧ Quic.DeriveKeys.ARM64.Grants os (derivePC base) t := by
  obtain ⟨code,rd,wr,pad,rest⟩ := g.derive t (r.available e) side r.args
  refine ⟨⟨r.pc,r.live,workAlign e r.sp,?_,g.childEnd,code,?_,rd,wr,?_,?_,pad⟩,rest⟩
  · rw [r.sp,workNat e];have := e.room;omega
  · intro i fit
    obtain ⟨f,w⟩ := g.childFree i fit
    have dst : reg t 1 = atByte (pointers base s).dst side.start := congrArg Quic.DeriveKeys.Args.dst r.args
    refine ⟨?_,?_⟩
    · unfold Quic.DeriveKeys.ARM64.free
      rw [r.sp,workNat e]
      have := e.room
      unfold stackFree at f
      unfold Quic.MessageHash.offset
      unfold atByte at f
      omega
    · change ¬within (reg t 1) 48 _
      rw [dst];exact fun hit => w (e.buffers.half hit)
  · rw [r.low,r.args];exact (armLayout e.stack).deriveArgs e.buffers side
  · rw [r.args];exact packetLabels (r.progress.pool e.buffers le e.literal)

#print axioms ForExpand.entry
#print axioms ForDerive.entry
end Quic.InitialDerive.ARM64
