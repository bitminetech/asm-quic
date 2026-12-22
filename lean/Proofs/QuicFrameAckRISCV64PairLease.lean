import Expected.QuicFrameAckRISCV64PairLease
import Proofs.QuicFrameAckRISCV64PairMemory

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.Vget (relativeAddress)
open Quic.TPRead (Stores)
open PairCall (stack output)
open Quic.V2.RISCV64 (Guest Grants slot outAt savePhys)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {wire : Wire}
  {i n : Nat} {v : Address}

theorem pairPosition (e : Loaded l a) (s : RAMMachine) :
    (pairGuest a s).base = (V2.Linked.sites .linuxRV).entry ∧
    (pairGuest a s).leaf = (V2.Linked.sites .linuxRV).leaf ∧
    (pairGuest a s).resume = (linkMap .linuxRV).entry + 330 := by
  have eq := l.elfFixed (by simp)
  have child : (pairGuest a s).base = (a.calls (PairCall.site .linuxRV)).actualEntry := rfl
  rw [child,(a.calls _).entryIdentity,(e.link _).1,(e.link _).2.2,eq,
    pairResume e,resume,e.located.entry,l.entryIdentity,e.incoming.1]
  have leaf : (pairGuest a s).leaf = (V2.Linked.sites .linuxRV).leaf +
      (a.calls (PairCall.site .linuxRV)).slide := rfl
  rw [leaf,(e.link _).2.2,eq]
  exact ⟨rfl,rfl,rfl⟩

theorem pairAligned (e : Loaded l a) (s : RAMMachine) (i : Nat) :
    Sail.BitVec.access (relativeAddress (pairGuest a s).base (2 * i)) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have even : (pairGuest a s).base.toNat % 4 = 0 := by rw [(pairPosition e s).1];decide +kernel
  simp only [relativeAddress,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem pairFetch (e : Loaded l a) (d : PairGrant l a) (s : RAMMachine) (f : PlatformFrame a t)
    (i : Nat) (hi : i < 14) : InitialFetchGranules (pairMap a t) t
      (relativeAddress (pairGuest a s).base (2 * i))
      (V2.RISCV64.halfword (2 * i)) (V2.RISCV64.halfword (2 * i+2)) := by
  have first : ∀ j : Fin 14, (V2.RISCV64.sites[j.val]'(Nat.lt_of_lt_of_le j.isLt (by decide))).offset = 2 * j.val := by decide +kernel
  have eq := first ⟨i,hi⟩
  rw [pairBase e,← show (V2.RISCV64.sites[i]'(Nat.lt_of_lt_of_le hi (by decide))).offset = 2 * i from eq]
  exact d.fetch t f _ (List.getElem_mem _)

end Quic.FrameAck.RISCV64
