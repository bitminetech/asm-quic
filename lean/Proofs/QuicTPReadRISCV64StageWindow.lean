import Proofs.QuicTPReadRISCV64Setup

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
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def Retained (s t : RAMMachine) : Prop :=
  ∀ j ∈ [Register.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27],
    t.regs.get? j = s.regs.get? j

theorem Retained.word {j : Nat} {x : Address} (h : Retained s t)
    (live : xreg j ∈ [Register.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27])
    (v : HasWord s j x) : HasWord t j x := by
  unfold HasWord at *
  rw [h _ live];exact v

structure WindowAt (l : Load .linuxRV) (a : Invocation) (k : ReadKind) (s t : RAMMachine)
    (cur last : Address) (wire : Wire) : Prop where
  pc : At (a := a) l t (readOffset k + 46)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  slot : HasWord t 14 (a.b.slot .linuxRV)
  kept : Retained s t
  args : Arguments .linuxRV a.b (bytes a s) (bytes a t) cur last wire
  data : Stores (fun v => mappedBytes (mapping a t) v 1) (a.b.slot .linuxRV) (window wire)

def stageLog (k : ReadKind) (b : Buffers) (cur : Address) (wire : Wire) :=
  testLog k b ++ setupLog k b wire ++
    copyLog (byteLog k b cur) 0 (window wire).length

theorem stageLog_public (k : ReadKind) (b : Buffers) (cur : Address) (x y : Wire)
    (eq : x.length = y.length) : stageLog k b cur x = stageLog k b cur y := by
  simp only [stageLog,setupLog,chooseLog,copy_size,eq]

theorem stageWindow (k : ReadKind) (e : Loaded l a) (c : Children RAMMachine)
    (seg : Segment a.b (bytes a s) cur last wire) (ne : wire ≠ [])
    (pc : At (a := a) l s (readOffset k))
    (sp : HasWord s 2 (a.b.fp .linuxRV)) (src : HasWord s 10 cur) (bound : HasWord s 11 last) :
    ∃ t, Route engine .linuxRV a.b c ((stageLog k a.b cur wire).map Observation.step) s t ∧
      WindowAt l a k s t cur last wire := by
  have positive : wire.length ≠ 0 := by simpa using ne
  have check := testRange k e c seg pc src bound
  simp only [positive,if_false] at check
  let u := skipStep l.actualEntry (readOffset k) s
  have same : bytes a u = bytes a s := bytesSkip
  have here : Segment a.b (bytes a u) cur last wire := by rw [same];exact seg
  obtain ⟨v,lead,h⟩ := setup k e c here check.2 sp.skip src.skip bound.skip
  obtain ⟨t,path,done,pos,data⟩ := copyWindow (k := k) e c
    (here.transfer e.geometry h.args.change) ne h.pc h.src h.slot h.len h.index
  have kept : Retained s t := by
    intro j hj
    have one : j ∉ [Register.PC,.nextPC,.x15,.x16,.x17] := by
      intro bad
      simp only [List.mem_cons,List.not_mem_nil,or_false] at bad
      rcases bad with rfl|rfl|rfl|rfl|rfl <;> simp at hj
    have two : j ∉ [Register.PC,.nextPC,.x13,.x14,.x15] := by
      intro bad
      simp only [List.mem_cons,List.not_mem_nil,or_false] at bad
      rcases bad with rfl|rfl|rfl|rfl|rfl <;> simp at hj
    rw [done.kept j one,h.kept j two]
    unfold u skipStep stage
    rw [read_put_other _ _ _ _ (show j ≠ .PC by rintro rfl; simp at hj),
      read_put_other _ _ _ _ (show j ≠ .nextPC by rintro rfl; simp at hj)]
  rw [show byteOffset k + 22 = readOffset k + 46 by cases k <;> rfl] at pos
  have args := h.args.copied e.geometry done.filled
  rw [same] at args
  rw [stageLog,List.map_append,List.map_append]
  exact ⟨t,(check.1.append lead).append path,pos,kept.word (by decide) sp,done.slot,kept,args,data⟩

end Quic.TPRead.RISCV64
