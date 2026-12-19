import Proofs.QuicTPReadX86StoreSites
import Proofs.QuicTPReadLimitSlot

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def writeSite : LimitSlot → Nat
  | .idle => 646
  | .udp => 674
  | .maxData => 689
  | .localStream => 704
  | .remoteStream => 719
  | .streams => 753
  | .exponent => 808
  | .delay => 843
  | .cidLimit => 872

def jumpSite : LimitSlot → Nat
  | .idle => 650
  | .udp => 678
  | .maxData => 693
  | .localStream => 708
  | .remoteStream => 723
  | .streams => 757
  | .exponent => 812
  | .delay => 847
  | .cidLimit => 876

def jumpDistance : LimitSlot → Nat
  | .idle => 653
  | .udp => 625
  | .maxData => 610
  | .localStream => 595
  | .remoteStream => 580
  | .streams => 546
  | .exponent => 491
  | .delay => 456
  | .cidLimit => 427

def writeLog (j : LimitSlot) (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (writeSite j),4,
    [(.write,cell p b (j.offset p),8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (jumpSite j),5,[]⟩]

theorem writeScope (j : LimitSlot) (e : Loaded l a) : Scoped os.profile a.b (writeLog j os.profile a.b) := by
  have ok : writes os.profile a.b (cell os.profile a.b (j.offset os.profile)) 8 :=
    .inr (e.geometry.frameWord (j.fit _) (by decide))
  refine .cons (e.geometry.observed (d := writeSite j)
    (by rw [size os];cases j <;> decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b (j.offset os.profile),8)) ok)) ?_
  exact .cons (e.geometry.observed (d := jumpSite j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) .empty

def updated (j : LimitSlot) (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp + BitVec.ofNat 64 j.displacement) s.regs.rdx,rip := s.rip+4}

def leave (j : LimitSlot) (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip + 5 + BitVec.ofNat 64 (jumpDistance j))

theorem storeSteps (j : LimitSlot) (e : Loaded l a)
    (h : LoopAt a s (writeSite j) cur wire q) (frame : Framed a (updated j s))
    (pc : (updated j s).rip = a.b.entry + BitVec.ofNat 64 (jumpSite j)) :
    Path engine os.profile a.b (writeLog j os.profile a.b) s (leave j (updated j s)) := by
  have stage : stageOffset os.profile = 96 := by cases os <;> rfl
  have base := h.stage
  rw [Buffers.stage,stage] at base
  cases j with
  | idle =>
    have steps := (writeOpStep0 e h.frame h.live h.pc).append
      (writeOpStep1 (s := writeOp0 s) e frame h.live pc)
    change (writeOp0 s).rip = _ at pc
    simpa [writeLog,observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,base,h.pc,pc,cell,LimitSlot.offset,
      stage,LimitSlot.displacement,writeSite,jumpSite,BitVec.add_assoc] using steps
  | udp =>
    have steps := (writeOpStep2 e h.frame h.live h.pc).append
      (writeOpStep3 (s := writeOp2 s) e frame h.live pc)
    change (writeOp2 s).rip = _ at pc
    simpa [writeLog,observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,base,h.pc,pc,cell,LimitSlot.offset,
      stage,LimitSlot.displacement,writeSite,jumpSite,BitVec.add_assoc] using steps
  | maxData =>
    have steps := (writeOpStep4 e h.frame h.live h.pc).append
      (writeOpStep5 (s := writeOp4 s) e frame h.live pc)
    change (writeOp4 s).rip = _ at pc
    simpa [writeLog,observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,base,h.pc,pc,cell,LimitSlot.offset,
      stage,LimitSlot.displacement,writeSite,jumpSite,BitVec.add_assoc] using steps
  | localStream =>
    have steps := (writeOpStep6 e h.frame h.live h.pc).append
      (writeOpStep7 (s := writeOp6 s) e frame h.live pc)
    change (writeOp6 s).rip = _ at pc
    simpa [writeLog,observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,base,h.pc,pc,cell,LimitSlot.offset,
      stage,LimitSlot.displacement,writeSite,jumpSite,BitVec.add_assoc] using steps
  | remoteStream =>
    have steps := (writeOpStep8 e h.frame h.live h.pc).append
      (writeOpStep9 (s := writeOp8 s) e frame h.live pc)
    change (writeOp8 s).rip = _ at pc
    simpa [writeLog,observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,base,h.pc,pc,cell,LimitSlot.offset,
      stage,LimitSlot.displacement,writeSite,jumpSite,BitVec.add_assoc] using steps
  | streams =>
    have steps := (writeOpStep10 e h.frame h.live h.pc).append
      (writeOpStep11 (s := writeOp10 s) e frame h.live pc)
    change (writeOp10 s).rip = _ at pc
    simpa [writeLog,observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,base,h.pc,pc,cell,LimitSlot.offset,
      stage,LimitSlot.displacement,writeSite,jumpSite,BitVec.add_assoc] using steps
  | exponent =>
    have steps := (writeOpStep12 e h.frame h.live h.pc).append
      (writeOpStep13 (s := writeOp12 s) e frame h.live pc)
    change (writeOp12 s).rip = _ at pc
    simpa [writeLog,observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,base,h.pc,pc,cell,LimitSlot.offset,
      stage,LimitSlot.displacement,writeSite,jumpSite,BitVec.add_assoc] using steps
  | delay =>
    have steps := (writeOpStep14 e h.frame h.live h.pc).append
      (writeOpStep15 (s := writeOp14 s) e frame h.live pc)
    change (writeOp14 s).rip = _ at pc
    simpa [writeLog,observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,base,h.pc,pc,cell,LimitSlot.offset,
      stage,LimitSlot.displacement,writeSite,jumpSite,BitVec.add_assoc] using steps
  | cidLimit =>
    have steps := (writeOpStep16 e h.frame h.live h.pc).append
      (writeOpStep17 (s := writeOp16 s) e frame h.live pc)
    change (writeOp16 s).rip = _ at pc
    simpa [writeLog,observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,base,h.pc,pc,cell,LimitSlot.offset,
      stage,LimitSlot.displacement,writeSite,jumpSite,BitVec.add_assoc] using steps

theorem storeLimit (j : LimitSlot) {value : Nat} (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s (writeSite j) cur wire q) (next : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (val : s.regs.rdx = (BitVec.ofNat 64 value)) (fit : value < 2^64) :
    ∃ t, Route engine os.profile a.b c ((writeLog j os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 1308 cur wire {q with limits := j.put q.limits value} ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
  have g := e.geometry
  have stage : stageOffset os.profile = 96 := by cases os <;> rfl
  let u := updated j s
  have addr : s.regs.rbp + BitVec.ofNat 64 j.displacement = cell os.profile a.b (j.offset os.profile) := by
    rw [h.stage,Buffers.stage,cell,LimitSlot.offset,BitVec.ofNat_add,BitVec.add_assoc]
  have ok : writes os.profile a.b (cell os.profile a.b (j.offset os.profile)) 8 :=
    .inr (g.frameWord (j.fit _) (by decide))
  obtain ⟨frame,store⟩ := store_at (t := u) (w := BitVec.ofNat 64 value) e h.frame ok
    (by rw [← addr,← val];rfl)
  obtain ⟨mem,preserved⟩ := h.mem.writeLimit g j fit
    (by intro i hi;simp [saved] at hi;rw [stage];omega) store
  have pc : u.rip = a.b.entry + BitVec.ofNat 64 (jumpSite j) := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];cases j <;> rfl
  have path := storeSteps j e h frame pc
  have target : u.rip + 5 + BitVec.ofNat 64 (jumpDistance j) = a.b.entry + 1308 := by
    rw [pc];simp only [BitVec.add_assoc];cases j <;> rfl
  change Path engine os.profile a.b _ s (leave j u) at path
  have canon : canonical (a.b.entry+1308) = true :=
    (e.executable _ (g.site (d := 1308) (by rw [size os];decide))).2
  rw [leave,target,Cpu.setRipChecked,if_pos canon] at path
  exact ⟨_,.block path (writeScope j e),⟨frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
    h.stage,h.df,h.ambient,mem⟩,(preserved 24 (by rw [stage];decide)).trans next⟩

end Quic.TPRead.X86_64
