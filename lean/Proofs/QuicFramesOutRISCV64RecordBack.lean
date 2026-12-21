import Proofs.QuicFramesOutRISCV64RecordEffect
noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {m : Bytes} {c : Address} {count : UInt64} {t : RAMMachine}

variable {n : Nat}

def afterRecord := callOffset Call.cryptoRecord + 4

theorem BeforeRecord.back (pre : BeforeRecord l a m n c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count) :
    let u := callStep l.actualEntry (callOffset Call.cryptoRecord) (a.b.child Call.cryptoRecord.kind) s
    let t := AddRef.RISCV64.returned (recordArgs a u)
    AtRecord a m c u → Active l a t afterRecord n := by
  intro u t h
  have act := pre.active
  have link : (recordArgs a u).target = resume a.b Call.cryptoRecord := by
    simp only [recordArgs,h.link,Option.getD_some]
  have pc := AddRef.RISCV64.returned_pc (recordArgs a u)
  rw [link,resume,e.located.entry] at pc
  have kept := AddRef.RISCV64.returned_regs (recordArgs a u)
  refine ⟨⟨pc,h.platform e z data⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.cryptoRecord) (a.b.child Call.cryptoRecord.kind) s) 2 _ := act.sp.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.cryptoRecord) (a.b.child Call.cryptoRecord.kind) s) 25 _ := act.arena.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.cryptoRecord) (a.b.child Call.cryptoRecord.kind) s) 21 _ := act.packet.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.cryptoRecord) (a.b.child Call.cryptoRecord.kind) s) 9 _ := act.connection.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.cryptoRecord) (a.b.child Call.cryptoRecord.kind) s) 19 _ := act.cursor.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.cryptoRecord) (a.b.child Call.cryptoRecord.kind) s) 20 _ := act.limit.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.cryptoRecord) (a.b.child Call.cryptoRecord.kind) s) 23 _ := act.report.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.cryptoRecord) (a.b.child Call.cryptoRecord.kind) s) 24 _ := act.sprec.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.cryptoRecord) (a.b.child Call.cryptoRecord.kind) s) 18 _ := act.space.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset Call.cryptoRecord) (a.b.child Call.cryptoRecord.kind) s) 22 _ := act.start.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep

end Quic.FramesOut.RISCV64
