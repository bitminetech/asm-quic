import Proofs.QuicExpandLabelARM64Init
import Proofs.QuicExpandLabelARM64Data

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src dst : Address} {l : Memory}

variable {pc : Nat} {start : State}

def secretLog (base : Address) (s : State) : List Event :=
  [⟨base+96,4,[(.read,reg s 0,16)]⟩,⟨base+100,4,[(.write,work s+24,16)]⟩,
   ⟨base+104,4,[(.read,reg s 0+16,16)]⟩,⟨base+108,4,[(.write,work s+40,16)]⟩]

theorem secretPath (e : Entry os base s) (h : At base s t 96) (fixed : Local s t.mem)
    (args : ArgsSaved s t) (header : Header t.mem.read64 (spot s 832)) :
    ∃ u, Path (win os) base t (secretLog base s) u ∧ At base s u 112 ∧
      Local s u.mem ∧ ArgsSaved s u ∧ Secret s u.mem := by
  have r0 : t.mem.canRead (reg t 19) 8 = true := by
    rw [args.secret]
    simpa [offset] using fixed.stable.keep.readable _ _ (e.secretRead 0 8 (by decide))
  have r8 : t.mem.canRead (reg t 19+8) 8 = true := by
    rw [args.secret]
    exact fixed.stable.keep.readable _ _ (e.secretRead 8 8 (by decide))
  have p := one (s:=t) (k:=24) (fixed.code e) (by decide) h.pc h.live (dec24 (win os)) (op24_eq _ _ r0 r8)
  let v := op24 t
  have pc25 : v.pc = base+100 := by change t.pc+4 = _;rw [h.pc,atByte,BitVec.add_assoc];rfl
  have a : v.sp+24 = spot s 856 := by change t.sp+24 = _;rw [h.sp];exact workAdd s 24
  have b : v.sp+24+8 = spot s 864 := by rw [a];exact plus (bottom s) 856 8
  have w0 : v.mem.canWrite (v.sp+24) 8 = true := by rw [a];exact fixed.permit e (by decide)
  have w8 : v.mem.canWrite (v.sp+24+8) 8 = true := by rw [b];exact fixed.permit e (by decide)
  have q := one (s:=v) (k:=25) (fixed.code e) (by decide) pc25 h.live (dec25 (win os))
    (op25_eq _ _ (workAlign e (show v.sp = work s from h.sp)) w0 w8)
  let y := op25 v
  let m := t.mem.write64 (spot s 856) (reg v 9)
  have d1 : Changed s 856 8 t.mem m := stored e _ _ (by decide)
  have ym : y.mem = m.write64 (spot s 864) (reg v 10) := by unfold m;rw [← a,← b];rfl
  have d2 : Changed s 864 8 m y.mem := by rw [ym];exact stored e _ _ (by decide)
  have f := (fixed.next e d1 (by decide) (by decide) (by decide)).next e d2 (by decide) (by decide) (by decide)
  have pc26 : y.pc = base+104 := by change v.pc+4 = _;rw [pc25,BitVec.add_assoc];rfl
  have secret : reg y 19 = reg s 0 := args.secret
  have r16 : y.mem.canRead (reg y 19+16) 8 = true := by
    rw [secret];exact f.stable.keep.readable _ _ (e.secretRead 16 8 (by decide))
  have r24 : y.mem.canRead (reg y 19+16+8) 8 = true := by
    rw [secret,BitVec.add_assoc];exact f.stable.keep.readable _ _ (e.secretRead 24 8 (by decide))
  have r := one (s:=y) (k:=26) (f.code e) (by decide) pc26 h.live (dec26 (win os)) (op26_eq _ _ r16 r24)
  let z := op26 y
  have pc27 : z.pc = base+108 := by change y.pc+4 = _;rw [pc26,BitVec.add_assoc];rfl
  have c : z.sp+40 = spot s 872 := by change t.sp+40 = _;rw [h.sp];exact workAdd s 40
  have d : z.sp+40+8 = spot s 880 := by rw [c];exact plus (bottom s) 872 8
  have w16 : z.mem.canWrite (z.sp+40) 8 = true := by rw [c];exact f.permit e (by decide)
  have w24 : z.mem.canWrite (z.sp+40+8) 8 = true := by rw [d];exact f.permit e (by decide)
  have j := one (s:=z) (k:=27) (f.code e) (by decide) pc27 h.live (dec27 (win os))
    (op27_eq _ _ (workAlign e (show z.sp = work s from h.sp)) w16 w24)
  let u := op27 z
  let l := y.mem.write64 (spot s 872) (reg z 9)
  have d3 : Changed s 872 8 y.mem l := stored e _ _ (by decide)
  have um : u.mem = l.write64 (spot s 880) (reg z 10) := by unfold l;rw [← c,← d];rfl
  have d4 : Changed s 880 8 l u.mem := by rw [um];exact stored e _ _ (by decide)
  have g := (f.next e d3 (by decide) (by decide) (by decide)).next e d4 (by decide) (by decide) (by decide)
  have log : Path (win os) base t (secretLog base s) u := by
    unfold secretLog
    rw [← args.secret,← h.sp]
    exact p.trans (q.trans (r.trans j))
  refine ⟨u,log,⟨?_,h.live,h.sp,g.stable⟩,g,
    ⟨args.secret,args.label,args.labelLen,args.context,args.contextLen,args.length,args.dst⟩,?_,?_⟩
  · change z.pc+4 = _
    rw [pc27,BitVec.add_assoc];rfl
  · have eq : Same s t.mem u.mem 832 24 :=
      (((d1.same e (by decide) (by decide) (by decide)).trans
        (d2.same e (by decide) (by decide) (by decide))).trans
        (d3.same e (by decide) (by decide) (by decide))).trans
        (d4.same e (by decide) (by decide) (by decide))
    apply header.keep
    intro i hi
    rw [plus]
    exact eq.word e (by omega) (by omega) (by decide)
  · apply secretWords
    · rw [wordKept e d4 (by decide) (by decide) (by decide)]
      rw [wordKept e d3 (by decide) (by decide) (by decide)]
      rw [wordKept e d2 (by decide) (by decide) (by decide)]
      unfold m
      rw [word_roundtrip]
      change t.mem.read64 (reg t 19) = _
      rw [args.secret]
      simpa [atByte] using fixed.secretWord e (i:=0) (by decide)
    · rw [wordKept e d4 (by decide) (by decide) (by decide)]
      rw [wordKept e d3 (by decide) (by decide) (by decide)]
      rw [ym,word_roundtrip]
      change t.mem.read64 (reg t 19+8) = _
      rw [args.secret]
      exact fixed.secretWord e (i:=8) (by decide)
    · rw [wordKept e d4 (by decide) (by decide) (by decide)]
      unfold l
      rw [word_roundtrip]
      change y.mem.read64 (reg y 19+16) = _
      rw [secret]
      exact f.secretWord e (i:=16) (by decide)
    · rw [um,word_roundtrip]
      change y.mem.read64 (reg y 19+16+8) = _
      rw [secret,BitVec.add_assoc]
      exact f.secretWord e (i:=24) (by decide)

end Quic.ExpandLabel.ARM64
