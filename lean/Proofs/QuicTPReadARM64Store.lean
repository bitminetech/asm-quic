import Proofs.QuicTPReadARM64StoreSites
import Proofs.QuicTPReadLimitSlot

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 900000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def writeSite : LimitSlot → Nat
  | .idle => 560
  | .udp => 584
  | .maxData => 600
  | .localStream => 616
  | .remoteStream => 632
  | .streams => 660
  | .exponent => 708
  | .delay => 740
  | .cidLimit => 764

def jumpSite : LimitSlot → Nat
  | .idle => 564
  | .udp => 588
  | .maxData => 604
  | .localStream => 620
  | .remoteStream => 636
  | .streams => 664
  | .exponent => 712
  | .delay => 744
  | .cidLimit => 768

def jumpDistance : LimitSlot → Nat
  | .idle => 504
  | .udp => 480
  | .maxData => 464
  | .localStream => 448
  | .remoteStream => 432
  | .streams => 404
  | .exponent => 356
  | .delay => 324
  | .cidLimit => 300

def writeLog (j : LimitSlot) (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (writeSite j),4,
    [(.write,cell p b (j.offset p),8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (jumpSite j),4,[]⟩]

theorem writeScope (j : LimitSlot) (e : Loaded l a) : Scoped os.profile a.b (writeLog j os.profile a.b) := by
  have ok : writes os.profile a.b (cell os.profile a.b (j.offset os.profile)) 8 :=
    .inr (e.geometry.frameWord (j.fit _) (by decide))
  refine .cons (e.geometry.observed (d := writeSite j)
    (by rw [size os];cases j <;> decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b (j.offset os.profile),8)) ok)) ?_
  exact .cons (e.geometry.observed (d := jumpSite j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) .empty

def updated (j : LimitSlot) (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp + BitVec.ofNat 64 (160 + j.displacement)) (reg s 1),pc := s.pc+4}

def leave (j : LimitSlot) (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc + BitVec.ofNat 64 (jumpDistance j)}

theorem storeSteps (j : LimitSlot) (e : Loaded l a)
    (h : LoopAt a s (writeSite j) cur wire q) (frame : Framed a (updated j s))
    (pc : (updated j s).pc = a.b.entry + BitVec.ofNat 64 (jumpSite j)) :
    Path engine os.profile a.b (writeLog j os.profile a.b) s (leave j (updated j s)) := by
  have stage : stageOffset os.profile = 160 := by cases os <;> rfl
  have al : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact e.geometry.fp_aligned)
  have lo : s.mem.canWrite (s.sp + BitVec.ofNat 64 (j.offset os.profile)) 8 = true := by
    rw [h.sp]
    exact Framed.write e h.frame _ _ (.inr (e.geometry.frameWord (j.fit _) (by decide)))
  rw [LimitSlot.offset,stage] at lo
  cases j with
  | idle =>
    have steps := (writeOpStep0 e h.frame h.live h.pc al lo).append
      (writeOpStep1 (s := writeOp0 s) e frame h.live pc)
    have log : [observe a.b.entry 140 s,observe a.b.entry 141 (writeOp0 s)] =
        writeLog .idle os.profile a.b := by
      simp [observe,writeLog,cell,LimitSlot.offset,LimitSlot.displacement,writeSite,jumpSite,h.sp,stage]
    rw [← log]
    exact steps
  | udp =>
    have steps := (writeOpStep2 e h.frame h.live h.pc al lo).append
      (writeOpStep3 (s := writeOp2 s) e frame h.live pc)
    have log : [observe a.b.entry 146 s,observe a.b.entry 147 (writeOp2 s)] =
        writeLog .udp os.profile a.b := by
      simp [observe,writeLog,cell,LimitSlot.offset,LimitSlot.displacement,writeSite,jumpSite,h.sp,stage]
    rw [← log]
    exact steps
  | maxData =>
    have steps := (writeOpStep4 e h.frame h.live h.pc al lo).append
      (writeOpStep5 (s := writeOp4 s) e frame h.live pc)
    have log : [observe a.b.entry 150 s,observe a.b.entry 151 (writeOp4 s)] =
        writeLog .maxData os.profile a.b := by
      simp [observe,writeLog,cell,LimitSlot.offset,LimitSlot.displacement,writeSite,jumpSite,h.sp,stage]
    rw [← log]
    exact steps
  | localStream =>
    have steps := (writeOpStep6 e h.frame h.live h.pc al lo).append
      (writeOpStep7 (s := writeOp6 s) e frame h.live pc)
    have log : [observe a.b.entry 154 s,observe a.b.entry 155 (writeOp6 s)] =
        writeLog .localStream os.profile a.b := by
      simp [observe,writeLog,cell,LimitSlot.offset,LimitSlot.displacement,writeSite,jumpSite,h.sp,stage]
    rw [← log]
    exact steps
  | remoteStream =>
    have steps := (writeOpStep8 e h.frame h.live h.pc al lo).append
      (writeOpStep9 (s := writeOp8 s) e frame h.live pc)
    have log : [observe a.b.entry 158 s,observe a.b.entry 159 (writeOp8 s)] =
        writeLog .remoteStream os.profile a.b := by
      simp [observe,writeLog,cell,LimitSlot.offset,LimitSlot.displacement,writeSite,jumpSite,h.sp,stage]
    rw [← log]
    exact steps
  | streams =>
    have steps := (writeOpStep10 e h.frame h.live h.pc al lo).append
      (writeOpStep11 (s := writeOp10 s) e frame h.live pc)
    have log : [observe a.b.entry 165 s,observe a.b.entry 166 (writeOp10 s)] =
        writeLog .streams os.profile a.b := by
      simp [observe,writeLog,cell,LimitSlot.offset,LimitSlot.displacement,writeSite,jumpSite,h.sp,stage]
    rw [← log]
    exact steps
  | exponent =>
    have steps := (writeOpStep12 e h.frame h.live h.pc al lo).append
      (writeOpStep13 (s := writeOp12 s) e frame h.live pc)
    have log : [observe a.b.entry 177 s,observe a.b.entry 178 (writeOp12 s)] =
        writeLog .exponent os.profile a.b := by
      simp [observe,writeLog,cell,LimitSlot.offset,LimitSlot.displacement,writeSite,jumpSite,h.sp,stage]
    rw [← log]
    exact steps
  | delay =>
    have steps := (writeOpStep14 e h.frame h.live h.pc al lo).append
      (writeOpStep15 (s := writeOp14 s) e frame h.live pc)
    have log : [observe a.b.entry 185 s,observe a.b.entry 186 (writeOp14 s)] =
        writeLog .delay os.profile a.b := by
      simp [observe,writeLog,cell,LimitSlot.offset,LimitSlot.displacement,writeSite,jumpSite,h.sp,stage]
    rw [← log]
    exact steps
  | cidLimit =>
    have steps := (writeOpStep16 e h.frame h.live h.pc al lo).append
      (writeOpStep17 (s := writeOp16 s) e frame h.live pc)
    have log : [observe a.b.entry 191 s,observe a.b.entry 192 (writeOp16 s)] =
        writeLog .cidLimit os.profile a.b := by
      simp [observe,writeLog,cell,LimitSlot.offset,LimitSlot.displacement,writeSite,jumpSite,h.sp,stage]
    rw [← log]
    exact steps

theorem storeLimit (j : LimitSlot) {value : Nat} (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s (writeSite j) cur wire q) (next : reg s 26 = last)
    (val : reg s 1 = (BitVec.ofNat 64 value)) (fit : value < 2^64) :
    ∃ t, Route engine os.profile a.b c ((writeLog j os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 1068 cur wire {q with limits := j.put q.limits value} ∧
      reg t 26 = last := by
  have g := e.geometry
  have stage : stageOffset os.profile = 160 := by cases os <;> rfl
  let u := updated j s
  have addr : s.sp + BitVec.ofNat 64 (160 + j.displacement) = cell os.profile a.b (j.offset os.profile) := by
    rw [h.sp,cell,LimitSlot.offset,stage]
  have ok : writes os.profile a.b (cell os.profile a.b (j.offset os.profile)) 8 :=
    .inr (g.frameWord (j.fit _) (by decide))
  obtain ⟨frame,store⟩ := store_at (t := u) (w := BitVec.ofNat 64 value) e h.frame ok
    (by rw [← addr,← val];rfl)
  obtain ⟨mem,preserved⟩ := h.mem.writeLimit g j fit
    (by intro i hi;simp [saved] at hi;rw [stage];omega) store
  have pc : u.pc = a.b.entry + BitVec.ofNat 64 (jumpSite j) := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];cases j <;> rfl
  have path := storeSteps j e h frame pc
  have target : u.pc + BitVec.ofNat 64 (jumpDistance j) = a.b.entry + 1068 := by
    rw [pc];simp only [BitVec.add_assoc];cases j <;> rfl
  change Path engine os.profile a.b _ s (leave j u) at path
  rw [leave,target] at path
  exact ⟨_,.block path (writeScope j e),⟨frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
    h.seen,h.ambient,mem⟩,next⟩

end Quic.TPRead.ARM64
