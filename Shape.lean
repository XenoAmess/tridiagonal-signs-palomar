module

public import Blocks
public import Quota

@[expose] public section

namespace Signs

def sandwich (p : Bool) (i b k : Nat) : List Bool :=
  List.replicate i p ++ List.replicate b (!p) ++ List.replicate k p

def triCost (i b k : Nat) : Int := f (i+k)*f b + 2*f i*f b*f k

end Signs
