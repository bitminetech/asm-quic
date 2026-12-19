import Proofs.QuicTPReadRISCV64TokenContinue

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


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def tokenEndLog (b : Buffers) : List Event :=
  [⟨address b.entry 688,fetchWidth (address b.entry 688) 688,[]⟩,
   ⟨address b.entry 706,fetchWidth (address b.entry 706) 706,[]⟩]

theorem tokenEndScope (e : Loaded l a) : Scoped .linuxRV a.b (tokenEndLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 688)
    (by change 688 + _ ≤ 1088;have := (fw 688).2;omega) (fw 688).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 706)
    (by change 706 + _ ≤ 1088;have := (fw 706).2;omega) (fw 706).1 noAccess) ?_
  exact .empty

theorem tokenEnd (e : Loaded l a) (c : Children RAMMachine)
    (sz : v.length = 16) (fresh : 2 ∉ q.seen) (done : ByteTokenAt l a s cur last wire v q 16) :
    ∃ t, Route engine .linuxRV a.b c ((tokenEndLog a.b).map Observation.step) s t ∧
      LoopAt l a t 872 cur wire (tokenState q v) ∧ HasWord t 24 last := by
  have h := done.mark
  have zero : HasWord s 12 0 := done.count
  have test := one_branch e h.pc (lhs := 12) (rhs := 0) (target := 706) (by decide +kernel)
    (tokenMoveDecode16 s (e.controls _ h.pc.frame).2.1) .eq 18 0 0
    (.inr (validReg _ (by decide))) (.inl rfl) zero rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let u := jumpStep l.actualEntry 688 s (address l.actualEntry 706)
  have p : At (a := a) l u 706 := test.2
  have m : MarkedAt l a u 706 cur wire q 2 := h.jump p
  obtain ⟨r,pc⟩ := one_jal e p (dest := 872) (by decide +kernel)
    (tokenMoveDecode23 u (e.controls _ p.frame).2.1) 166 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 706 u (address l.actualEntry 872)
  have log : [observe (address l.actualEntry 688) 688 s,observe (address l.actualEntry 706) 706 u] =
      tokenEndLog a.b := by rw [← e.located.entry];rfl
  have path : Path engine .linuxRV a.b (tokenEndLog a.b) s t := by
    rw [← log];exact test.1.path.append r.path
  exact ⟨t,.block path (tokenEndScope e),
    ⟨pc,m.sp.jump,m.conn.jump,m.cursor.jump,m.stop.jump,m.seen.jump,
      h.mem.tokenDone e.geometry fresh sz done.filled⟩,done.finish.jump.jump⟩

def unalignedLog (b : Buffers) (cur : Address) :=
  byteStartLog b ++ copyLog (tokenByteLog b cur) 0 16 ++ tokenEndLog b ++ resumeLoopLog b

theorem unalignedCount (b : Buffers) (cur : Address) :
    (unalignedLog b cur).length = 129 := by
  rw [unalignedLog,List.length_append,List.length_append,List.length_append,
    copyLog_length (tokenByteLog b cur) (k := 7) (fun _ => rfl)]
  rfl

theorem unalignedToken (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s 630 cur wire q 2) (finish : HasWord s 24 last)
    (seg : Segment a.b (bytes a a.initial) cur last v) (sz : v.length = 16)
    (fresh : 2 ∉ q.seen) (unaligned : tokenMask .linuxRV a.b cur ≠ 0)
    (rem : Remaining a.b (bytes a a.initial) last xs) :
    ∃ t, Route engine .linuxRV a.b c ((unalignedLog a.b cur).map Observation.step) s t ∧
      LoopAt l a t 66 last xs (tokenState q v) := by
  obtain ⟨u,first,start⟩ := byteStart e c h finish unaligned v
  obtain ⟨y,loop,done⟩ := rounds_run (cpu := engine) (p := .linuxRV) (b := a.b) (c := c)
    (tokenByteLog a.b cur) (fun i t => ByteTokenAt l a t cur last wire v q i) 16
    (fun _ hi _ h => tokenByteRound e c seg sz fresh hi h) start
  obtain ⟨w,tail,out,kept⟩ := tokenEnd e c sz fresh done
  obtain ⟨t,back,resumed⟩ := resumeLoop e c out kept rem
  refine ⟨t,?_,resumed⟩
  simp only [unalignedLog,List.map_append]
  exact ((first.append loop).append tail).append back

end Quic.TPRead.RISCV64
