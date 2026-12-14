module class_home.held

export record Holder s
    held~s

export class Hold s
    fn hold x -> r : x~s, r~Holder s
        Holder x
