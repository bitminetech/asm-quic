import Proofs.QuicConnFindODCIDContract

namespace Quic.ConnFindODCID.Registered
open Quic.Put24.Contract (Profile Event)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def join (a b : Trace) : Trace := ⟨a.fetches ++ b.fetches, a.data ++ b.data⟩

def emit (base : Word) (ops : List (Nat × Nat)) (data : List Event) : Trace :=
  ⟨ops.map (fun (off,width) => ⟨.fetch,base + BitVec.ofNat 64 off,width⟩),data⟩

def emptyTrace (p : Profile) (base : Word) : Trace :=
  emit base (scanned p [] ++ span p (sites p).miss ((sites p).store-1)) []

def cycleTrace (p : Profile) (base : Word) (b : Buffers) (i : Nat) (c : Check) : Trace :=
  let s := sites p
  emit base (span p s.start (s.checked[c.ordinal]?.getD s.start) ++
    if c = .hit then [] else advance p) (slotEvents b i c)

def loopTrace (p : Profile) (base : Word) (b : Buffers) (i : Nat) (cs : List Check) : Trace :=
  let s := sites p
  emit base (scanned p cs ++
    if cs.getLast? = some .hit then [] else span p s.miss (s.store-1))
    ((cs.zipIdx i).flatMap fun (c,j) => slotEvents b j c)

def startTrace (p : Profile) (base : Word) (b : Buffers) : Trace :=
  emit base (span p 0 ((sites p).start-1))
    [⟨.read,b.capacity,8⟩,⟨.read,b.cid,8⟩,⟨.read,b.node+920,8⟩,
     ⟨.read,b.node+912,8⟩,⟨.read,b.socket,8⟩]

def endTrace (p : Profile) (base : Word) (b : Buffers) (sp : Word) : Trace :=
  emit base (span p (sites p).store (image p).length)
    (⟨.write,b.output,8⟩ :: if p.stack = 8 then [⟨.read,sp,8⟩] else [])

theorem traced (p : Profile) (base : Word) (b : Buffers) (sp link : Word) (cs : List Check) :
    trace p ⟨base,b,sp,link,.lookup cs⟩ = join (startTrace p base b)
      (join (loopTrace p base b 0 cs) (endTrace p base b sp)) := by
  have suffix : span p (sites p).miss (image p).length =
      span p (sites p).miss ((sites p).store-1) ++ span p (sites p).store (image p).length := by
    cases p <;> rfl
  by_cases h : cs.getLast? = some .hit <;>
    simp [trace,pathInstructions,dataEvents,join,startTrace,loopTrace,endTrace,emit,h,
      suffix,List.map_append,List.append_assoc]

def visits (r : Read memory) (m : memory) (b : Buffers) (i n : Nat) :=
  checks (r.query m b) ((List.range' i n).map fun j => r.slot m (slotAddress b ConnAt.tableOffset j))

theorem visits_initial (r : Read memory) (m : memory) (b : Buffers)
    (t : r.table m b = ConnAt.tableOffset) :
    checks (r.query m b) (r.slots m b) = visits r m b 0 (r.count m b) := by
  simp [visits,Read.slots,t,List.range_eq_range']

def found (i : Nat) (cs : List Check) : Word :=
  BitVec.ofNat 64 (((hitAt i cs).map (ConnAt.slotOffset ConnAt.tableOffset)).getD 0)

theorem stepTrace (p : Profile) (base : Word) (b : Buffers) (i : Nat) (c : Check)
    (cs : List Check) (skip : c ≠ .hit) :
    loopTrace p base b i (c :: cs) = join (cycleTrace p base b i c)
      (loopTrace p base b (i+1) cs) := by
  have last : ((c :: cs).getLast? = some .hit) ↔ cs.getLast? = some .hit := by
    cases cs <;> simp [skip]
  simp [loopTrace,join,cycleTrace,emit,scanned,last,skip,List.zipIdx_cons,List.append_assoc]

theorem hitTrace (p : Profile) (base : Word) (b : Buffers) (i : Nat) :
    loopTrace p base b i [.hit] = cycleTrace p base b i .hit := by
  simp [loopTrace,cycleTrace,scanned,List.zipIdx_cons]

structure Scan (p : Profile) (base : Word) (r : Read memory) (m : memory) (b : Buffers)
    (S : Type) where
  run : S → Trace → S → Prop
  append : ∀ {s t u a d}, run s a t → run t d u → run s (join a d) u
  ready : Nat → Nat → S → Prop
  publish : Word → S → Prop
  empty : ∀ i s, ready i 0 s → ∃ t, run s (emptyTrace p base) t ∧ publish 0 t
  step : ∀ i n s, i < r.count m b → ready i (n+1) s →
    let c := check (r.query m b) (r.slot m (slotAddress b ConnAt.tableOffset i))
    ∃ t, run s (cycleTrace p base b i c) t ∧
      if c = .hit then publish (BitVec.ofNat 64 (ConnAt.slotOffset ConnAt.tableOffset i)) t
      else ready (i+1) n t

theorem Scan.execute {p : Profile} {base : Word} {r : Read memory} {m : memory} {b : Buffers}
    (scan : Scan p base r m b S) (i n : Nat) (s : S) (bound : i+n = r.count m b)
    (ok : scan.ready i n s) :
    ∃ t, scan.run s (loopTrace p base b i (visits r m b i n)) t ∧
      scan.publish (found i (visits r m b i n)) t := by
  induction n generalizing i s with
  | zero => exact scan.empty i s ok
  | succ n ih =>
    let c := check (r.query m b) (r.slot m (slotAddress b ConnAt.tableOffset i))
    have cs : visits r m b i (n+1) =
        if c = .hit then [.hit] else c :: visits r m b (i+1) n := by
      simp [visits,List.range'_succ,checks,c]
    obtain ⟨t,path,next⟩ := scan.step i n s (by omega) ok
    change scan.run s (cycleTrace p base b i c) t at path
    change (if c = .hit then _ else _) at next
    rw [cs]
    by_cases hit : c = .hit
    · rw [if_pos hit] at next ⊢
      rw [hit] at path
      rw [hitTrace]
      exact ⟨t,path,next⟩
    · rw [if_neg hit] at next ⊢
      obtain ⟨u,tail,res⟩ := ih (i+1) t (by omega) next
      rw [stepTrace _ _ _ _ _ _ hit]
      exact ⟨u,scan.append path tail,by simpa only [found,hitAt,if_neg hit] using res⟩

end Quic.ConnFindODCID.Registered
