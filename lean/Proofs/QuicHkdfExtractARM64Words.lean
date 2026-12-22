import Proofs.QuicHkdfExtractARM64Moving
namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


def wordsLog48 (base : Address) (s : State) (src : Address) : List Segment :=
  [.body [⟨base+192,4,[]⟩,
   ⟨base+196,4,[]⟩],
   .copy (copyLog base s src 840),
   .body [⟨base+200,4,[(.read,work s+376,8)]⟩,
   ⟨base+204,4,[]⟩]]

theorem words48 (e : Entry os base s) (arm : Armed base s t src 840 48)
    (hd : Headers s t.mem) (g : Source (bottom s) 1200 src)
    (ne : src ≠ 0) (source : Readable s.mem src 32) :
    ∃ u, Outer (win os) base t (wordsLog48 base s src) u ∧
      Ready base s t u src 840 896 64 := by
  have h := arm.atSite
  let z48 := t
  have pc48 : z48.pc = base+192 := h.pc
  have sp := h.sp
  have f48 := h.fixed
  have p48 := one (s:=z48) (k:=48) (f48.code e) (by decide) pc48 h.live (dec48 (win os))
    (op48_eq _ z48)
  let z49 := op48 z48
  have pc49 : z49.pc = base+196 := by
    change z48.pc+4 = _
    rw [pc48,BitVec.add_assoc];rfl
  have p49 := one (s:=z49) (k:=49) (f48.code e) (by decide) pc49 h.live (dec49 (win os))
    (op49_eq _ z49)
  let call50 := op49 z49
  have leaf : Leaf base s call50 840 200 := by
    refine ⟨h.live,h.sp,h.salt,h.ikm,h.dst,h.fixed,arm.dest,arm.amount,?_,by decide⟩
    change z49.pc+4 = _
    rw [pc49,BitVec.add_assoc];rfl
  have ptr : reg call50 2 = spot s 1184 := by
    change t.sp+368 = _
    rw [sp];exact workAdd s 368
  have pc : call50.pc = copyPC base := by
    change z49.pc+(-19940) = _
    rw [pc49,BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  obtain ⟨v,run,r,delta,filled⟩ := copyLeaf e leaf pc ptr arm.source g ne source
  let z50 := v
  have pc50 : z50.pc = base+200 := r.pc
  have sp := r.sp
  have f50 := r.fixed
  have sp50 : z50.sp = work s := sp
  have a50 : z50.sp+376 = spot s 1192 := by
    rw [sp50];exact workAdd s 376
  have g50 : z50.mem.canRead (z50.sp+376) 8 = true := by
    rw [a50];exact f50.read e (by decide)
  have p50 := one (s:=z50) (k:=50) (f50.code e) (by decide) pc50 r.live (dec50 (win os))
    (op50_eq _ z50 (workAlign e sp50) g50)
  change Path (win os) base z50 [⟨base+200,4,[(.read,z50.sp+376,8)]⟩] _ at p50
  rw [sp50] at p50
  let z51 := op50 z50
  have pc51 : z51.pc = base+204 := by
    change z50.pc+4 = _
    rw [pc50,BitVec.add_assoc];rfl
  have p51 := one (s:=z51) (k:=51) (f50.code e) (by decide) pc51 r.live (dec51 (win os))
    (op51_eq _ z51)
  let z52 := op51 z51
  refine ⟨z52,.cons (.body (p48.trans (p49))) (.cons (.copy run)
    (.cons (.body (p50.trans (p51))) (.done _))),
    ⟨?_,r.live,r.sp,r.salt,r.ikm,r.dst,r.fixed⟩,
    hd.keep e delta (by decide) (by decide) (by decide),filled,
    delta.delta.payload (k:=896) e.stack (by decide) (by decide) (by decide)⟩
  change z51.pc+52 = _
  rw [pc51,BitVec.add_assoc];rfl

def wordsLog74 (base : Address) (s : State) (src : Address) : List Segment :=
  [.body [⟨base+296,4,[]⟩,
   ⟨base+300,4,[]⟩],
   .copy (copyLog base s src 896),
   .body [⟨base+304,4,[(.read,work s+376,8)]⟩,
   ⟨base+308,4,[]⟩]]

theorem words74 (e : Entry os base s) (arm : Armed base s t src 896 74)
    (hd : Headers s t.mem) (g : Source (bottom s) 1200 src)
    (ne : src ≠ 0) (source : Readable s.mem src 32) :
    ∃ u, Outer (win os) base t (wordsLog74 base s src) u ∧
      Ready base s t u src 896 840 90 := by
  have h := arm.atSite
  let z74 := t
  have pc74 : z74.pc = base+296 := h.pc
  have sp := h.sp
  have f74 := h.fixed
  have p74 := one (s:=z74) (k:=74) (f74.code e) (by decide) pc74 h.live (dec74 (win os))
    (op74_eq _ z74)
  let z75 := op74 z74
  have pc75 : z75.pc = base+300 := by
    change z74.pc+4 = _
    rw [pc74,BitVec.add_assoc];rfl
  have p75 := one (s:=z75) (k:=75) (f74.code e) (by decide) pc75 h.live (dec75 (win os))
    (op75_eq _ z75)
  let call76 := op75 z75
  have leaf : Leaf base s call76 896 304 := by
    refine ⟨h.live,h.sp,h.salt,h.ikm,h.dst,h.fixed,arm.dest,arm.amount,?_,by decide⟩
    change z75.pc+4 = _
    rw [pc75,BitVec.add_assoc];rfl
  have ptr : reg call76 2 = spot s 1184 := by
    change t.sp+368 = _
    rw [sp];exact workAdd s 368
  have pc : call76.pc = copyPC base := by
    change z75.pc+(-20044) = _
    rw [pc75,BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  obtain ⟨v,run,r,delta,filled⟩ := copyLeaf e leaf pc ptr arm.source g ne source
  let z76 := v
  have pc76 : z76.pc = base+304 := r.pc
  have sp := r.sp
  have f76 := r.fixed
  have sp76 : z76.sp = work s := sp
  have a76 : z76.sp+376 = spot s 1192 := by
    rw [sp76];exact workAdd s 376
  have g76 : z76.mem.canRead (z76.sp+376) 8 = true := by
    rw [a76];exact f76.read e (by decide)
  have p76 := one (s:=z76) (k:=76) (f76.code e) (by decide) pc76 r.live (dec76 (win os))
    (op76_eq _ z76 (workAlign e sp76) g76)
  change Path (win os) base z76 [⟨base+304,4,[(.read,z76.sp+376,8)]⟩] _ at p76
  rw [sp76] at p76
  let z77 := op76 z76
  have pc77 : z77.pc = base+308 := by
    change z76.pc+4 = _
    rw [pc76,BitVec.add_assoc];rfl
  have p77 := one (s:=z77) (k:=77) (f76.code e) (by decide) pc77 r.live (dec77 (win os))
    (op77_eq _ z77)
  let z78 := op77 z77
  refine ⟨z78,.cons (.body (p74.trans (p75))) (.cons (.copy run)
    (.cons (.body (p76.trans (p77))) (.done _))),
    ⟨?_,r.live,r.sp,r.salt,r.ikm,r.dst,r.fixed⟩,
    hd.keep e delta (by decide) (by decide) (by decide),filled,
    delta.delta.payload (k:=840) e.stack (by decide) (by decide) (by decide)⟩
  change z77.pc+52 = _
  rw [pc77,BitVec.add_assoc];rfl

end Quic.HkdfExtract.ARM64
