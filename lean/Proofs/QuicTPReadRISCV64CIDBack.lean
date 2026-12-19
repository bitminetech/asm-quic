import Proofs.QuicTPReadRISCV64CIDCertify
import Proofs.QuicCidIsRISCV64Baseline

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}


open Quic.RISCV64.WordRAM


structure CIDBack (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (off : Nat)
    (cur last : Address) (wire : Wire) (q : Pending) (yes : Bool) : Prop where
  loop : LoopAt l a t off cur wire q
  finish : HasWord t 24 last
  result : wordAt (bytes a t) (cell .linuxRV a.b 168) = if yes then 1 else 0

theorem CIDArrived.back (h : CIDArrived a s k cur last wire v q) (e : Loaded l a)
    (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20)
    (pc : t.regs.get? .PC = some (cidResume k a.b)) (ctrl : ControlsAgree s t)
    (mem : Quic.CidIs.RISCV64.visibleMemory (cidCall a k) (cidGuest a s) {cidGuest a s with cpu := t}) :
    CIDBack l a t (cidOffset k+4) cur last wire q (matchesID (k.expected (peerContext a)) v) := by
  let result : Address := if matchesID (k.expected (peerContext a)) v then 1 else 0
  have g := e.geometry
  obtain ⟨count,size,value⟩ := h.operands e allowed small
  let out := cell .linuxRV a.b 168
  have key := h.keyEq e allowed small
  have val : Quic.CidIs.RISCV64.resultValue (cidCall a k) (cidGuest a s) = result := by
    unfold Quic.CidIs.RISCV64.resultValue
    rw [key]
    exact congrArg Prod.snd value
  unfold Quic.CidIs.RISCV64.visibleMemory at mem
  rw [key,val] at mem
  let done := patchWord s (a.physical out) result
  change t.mem = done.mem at mem
  have ok := wordSlot (a := a) g (d := 168) (by decide) (by decide)
  have fr : ResidentFrame a.footprint s done := resident_patchWord _ _ _ _ (by
    intro i hi
    rw [← e.writeLinear _ _ ok.1 i hi]
    exact e.writesApart _ _ ok.1 i hi)
  have resident : ResidentFrame a.footprint s t :=
    ⟨ctrl,fun i hi => by rw [mem];exact fr.ram i hi,fun i hi => by rw [mem];exact fr.retains i hi⟩
  have store : bytes a t = written (bytes a s) out result := by
    rw [show bytes a t = bytes a done from bytes_mem_congr mem]
    exact store_bytes (s := s) e ok.2 ok.1 result
  have kept : Retained s t := by
    intro j hj
    exact (ctrl j (by
      simp only [ScratchRegister]
      intro bad
      rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hj)).symm
  obtain ⟨after,answer⟩ := h.mem.spill g (d := 168) (by decide) (by decide)
    (by intro i hi;simp [saved] at hi;omega) store
  have back : At (a := a) l t (cidOffset k+4) := by
    refine ⟨?_,h.frame.trans resident⟩
    rw [← e.located.entry];exact pc
  exact ⟨⟨back,kept.word (by decide) h.sp,kept.word (by decide) h.conn,kept.word (by decide) h.cursor,
    kept.word (by decide) h.stop,kept.word (by decide) h.seen,after⟩,kept.word (by decide) h.finish,answer⟩

end Quic.TPRead.RISCV64
